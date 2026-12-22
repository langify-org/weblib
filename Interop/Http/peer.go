// Standard library adapters only. Every request and response stays in memory.
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"io"
	"mime"
	"mime/multipart"
	"net/http"
	"net/http/httptest"
	"net/http/httputil"
	"net/textproto"
	"os"
	"strings"
)

type sample struct {
	Kind, Raw, Body string
	Fields          [][2]string
	Keys, Parts     []string
}

// The harness uses one code point for each octet, including non-UTF-8 input.
func octets(s string) string {
	b := make([]byte, 0, len(s))
	for _, r := range s {
		if r > 255 {
			panic("not an octet")
		}
		b = append(b, byte(r))
	}
	return string(b)
}

func carrier(s string) string {
	var b strings.Builder
	for _, c := range []byte(s) {
		b.WriteRune(rune(c))
	}
	return b.String()
}

func lookup(h http.Header, keys []string) [][]string {
	out := make([][]string, len(keys))
	for i, k := range keys {
		values := h.Values(octets(k))
		out[i] = make([]string, len(values))
		for j, value := range values {
			out[i][j] = carrier(value)
		}
	}
	return out
}

type capture struct{ outgoing http.Header }

func (c *capture) RoundTrip(r *http.Request) (*http.Response, error) {
	c.outgoing = r.Header.Clone()
	return &http.Response{StatusCode: 200, Header: http.Header{}, Body: http.NoBody}, nil
}

func fields(s sample) any {
	var raw bytes.Buffer
	for _, kv := range s.Fields {
		raw.WriteString(octets(kv[0]) + ":" + octets(kv[1]) + "\r\n")
	}
	raw.WriteString("\r\n")
	fs, err := textproto.NewReader(bufio.NewReader(&raw)).ReadMIMEHeader()
	if err != nil {
		return nil
	}
	req := httptest.NewRequest("GET", "http://example.test/", nil)
	req.Header = http.Header(fs)
	record := &capture{}
	proxy := httputil.ReverseProxy{
		Rewrite:   func(*httputil.ProxyRequest) {},
		Transport: record,
	}
	proxy.ServeHTTP(httptest.NewRecorder(), req)
	if record.outgoing == nil {
		panic("no outgoing request")
	}
	return map[string]any{"distinct": lookup(req.Header, s.Keys), "relayed": lookup(record.outgoing, s.Keys)}
}

func envelope(s sample) any {
	_, params, err := mime.ParseMediaType(octets(s.Raw))
	if err != nil {
		return nil
	}
	b := params["boundary"]
	reader := multipart.NewReader(strings.NewReader(octets(s.Body)), b)
	var parts []string
	for {
		p, err := reader.NextRawPart()
		if err == io.EOF {
			break
		}
		if err != nil {
			return nil
		}
		data, err := io.ReadAll(p)
		if err != nil {
			return nil
		}
		parts = append(parts, carrier(string(data)))
	}
	return map[string]any{"boundary": carrier(b), "payloads": parts}
}

func compose(s sample) any {
	var out bytes.Buffer
	writer := multipart.NewWriter(&out)
	if writer.SetBoundary(octets(s.Raw)) != nil {
		return nil
	}
	header := make(textproto.MIMEHeader)
	for _, kv := range s.Fields {
		key := octets(kv[0])
		header[key] = append(header[key], octets(kv[1]))
	}
	for _, data := range s.Parts {
		p, err := writer.CreatePart(header)
		if err != nil {
			panic(err)
		}
		if _, err := io.WriteString(p, octets(data)); err != nil {
			panic(err)
		}
	}
	if err := writer.Close(); err != nil {
		panic(err)
	}
	return carrier(out.String())
}

func observe(s sample) any {
	raw := octets(s.Raw)
	switch s.Kind {
	case "boundary":
		var w multipart.Writer
		return w.SetBoundary(raw) == nil
	case "compose":
		return compose(s)
	case "fields":
		return fields(s)
	case "multipart", "padded", "lfOnly":
		return envelope(s)
	case "date", "timeError", "pivot":
		t, err := http.ParseTime(raw)
		if err != nil {
			return nil
		}
		u := t.UTC()
		return map[string]any{"utc": []int{u.Year(), int(u.Month()), u.Day(), u.Hour(), u.Minute(), u.Second()},
			"output": u.Format(http.TimeFormat)}
	case "media", "beforeEquals", "afterEquals", "duplicate", "escaped", "slots", "extension":
		name, params, err := mime.ParseMediaType(raw)
		if err != nil {
			return nil
		}
		for k, v := range params {
			params[k] = carrier(v)
		}
		return map[string]any{"essence": carrier(name), "params": params}
	default:
		return nil
	}
}

func main() {
	input := json.NewDecoder(os.Stdin)
	out := json.NewEncoder(os.Stdout)
	for {
		var s sample
		err := input.Decode(&s)
		if err == io.EOF {
			break
		}
		if err != nil {
			panic(err)
		}
		if err := out.Encode(observe(s)); err != nil {
			panic(err)
		}
	}
}

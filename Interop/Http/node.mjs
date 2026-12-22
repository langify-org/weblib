import { request, validateHeaderName, validateHeaderValue } from "node:http";
import { Duplex } from "node:stream";
import { MIMEType } from "node:util";

// Use the actual Node response parser, including llhttp. An in-memory
// socket supplies only inputs. No name folding or OWS processing here.
export function response(fields) {
  return new Promise((resolve, reject) => {
    const socket = new Duplex({read() {}, write(_, __, done) { done(); }});
    const req = request({createConnection: () => socket}, msg => {
      resolve({raw: msg.rawHeaders, distinct: msg.headersDistinct, combined: msg.headers});
      msg.resume();
    });
    req.on("error", reject);
    req.end();
    const head = fields.map(([k,v]) => k + ":" + v + "\r\n").join("");
    socket.push(Buffer.from("HTTP/1.1 200 OK\r\n" + head + "\r\n", "latin1"));
    socket.push(null);
  });
}

function valid(check) {
  try {
    check();
    return true;
  } catch (error) {
    if (["ERR_INVALID_HTTP_TOKEN", "ERR_INVALID_CHAR"].includes(error.code)) return false;
    throw error;
  }
}

export function lexical(raw) {
  return {
    token: valid(() => validateHeaderName(raw)),
    afterTrim: valid(() => validateHeaderValue("x-test", raw)),
  };
}

export function media(raw) {
  const m = new MIMEType(raw);
  return {spelling: m.toString(), essence: m.essence, params: [...m.params]};
}

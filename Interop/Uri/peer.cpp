#include <iostream>
#include <nlohmann/json.hpp>
#include <uriparser/Uri.h>

using nlohmann::json;
using std::string;

// Borrowed ranges refer to the input string for the life of this wrapper.
struct Uri : UriUriA {
    Uri() : UriUriA{} {}
    Uri(const Uri&) = delete;
    ~Uri() { uriFreeUriMembersA(this); }

    bool parse(const string& raw) {
        int rc = uriParseSingleUriExA(this, raw.data(), raw.data() + raw.size(), nullptr);
        if (rc != URI_SUCCESS && rc != URI_ERROR_SYNTAX) throw std::runtime_error("parse");
        return rc == URI_SUCCESS;
    }

    // Read the ranges directly. The pretty-printer can expand an IPv6 address.
    static json text(UriTextRangeA r) {
        return r.first ? json(string(r.first, r.afterLast)) : json(nullptr);
    }

    json parts() const {
        json authority = nullptr;
        if (hostText.first) {
            string host(hostText.first, hostText.afterLast);
            if (hostData.ip6 || hostData.ipFuture.first) host = "[" + host + "]";
            if (userInfo.first) host = string(userInfo.first, userInfo.afterLast) + "@" + host;
            if (portText.first) host += ":" + string(portText.first, portText.afterLast);
            authority = host;
        }
        string path = absolutePath ? "/" : "";
        for (auto p = pathHead; p; p = p->next) {
            if (p != pathHead || hostText.first) path += "/";
            path.append(p->text.first, p->text.afterLast);
        }
        return {text(scheme), authority, path, text(query), text(fragment)};
    }

    json resolve(const Uri& base, UriResolutionOptions mode) const {
        Uri target;
        if (uriAddBaseUriExA(&target, this, &base, mode)) throw std::runtime_error("resolve");
        return target.parts();
    }
};

static json observe(const json& row) {
    Uri ref, base;
    if (!ref.parse(row.at(1).get_ref<const string&>())) return nullptr;
    if (row.at(0) == "norm") {
        // The optional port flag drops leading zeros, a separate scheme choice.
        if (uriNormalizeSyntaxExA(&ref, URI_NORMALIZE_SCHEME | URI_NORMALIZE_USER_INFO |
                URI_NORMALIZE_HOST | URI_NORMALIZE_PATH | URI_NORMALIZE_QUERY |
                URI_NORMALIZE_FRAGMENT)) throw std::runtime_error("normalize");
        return ref.parts();
    }
    if (!base.parse(row.at(2).get_ref<const string&>())) throw std::runtime_error("bad base");
    return {ref.parts(), ref.resolve(base, URI_RESOLVE_STRICTLY),
            ref.resolve(base, URI_RESOLVE_IDENTICAL_SCHEME_COMPAT)};
}

int main() {
    for (string line; std::getline(std::cin, line);) {
        std::cout << observe(json::parse(line)) << '\n';
    }
}

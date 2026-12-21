#include <algorithm>
#include <iostream>
#include <nlohmann/json.hpp>

using nlohmann::json;

// The library names the last token first. Return the path from the root.
int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--version") {
        std::cout << json::meta()["version"]["string"].get<std::string>() << '\n';
        return 0;
    }
    for (std::string line; std::getline(std::cin, line);) {
        const auto text = json::parse(line).get<std::string>();
        try {
            json::json_pointer path(text);
            std::vector<std::string> keys;
            while (!path.empty()) {
                keys.push_back(path.back());
                path.pop_back();
            }
            std::reverse(keys.begin(), keys.end());
            std::cout << json(keys) << '\n';
        } catch (const json::parse_error&) {
            std::cout << "null\n";
        }
    }
}

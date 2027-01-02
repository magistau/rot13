use bufio;
use fmt;
use os;
use strings;

export fn main() void = {
	fmt::println("Enter string to encode:")!;
	let line = bufio::read_line(os::stdin)! as []u8;
	for (let i = 0z; i < len(line); i += 1) {
		if ('a' <= line[i] && line[i] - 'a' < 13 || 'A' <= line[i] && line[i] - 'A' < 13) {
			line[i] += 13;
		} else if ('a' <= line[i] && line[i] - 'a' < 26 || 'A' <= line[i] && line[i] - 'A' < 26) {
			line[i] -= 13;
		};
	};
	fmt::println("Encoded string:")!;
	fmt::println(strings::fromutf8(line)!)!;
};

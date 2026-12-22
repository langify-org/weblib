import com.google.common.net.MediaType;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.util.Base64;

// Framing only. Neither decoded values nor normal forms cross into the peer.
public final class Guava {
    private static String wire(String data) {
        return new String(Base64.getDecoder().decode(data), StandardCharsets.ISO_8859_1);
    }

    public static void main(String[] args) throws IOException {
        var rows = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII));
        for (String row; (row = rows.readLine()) != null;) {
            String[] pair = row.split(":", -1);
            if (pair.length != 2) throw new IOException("invalid pair");
            String left = wire(pair[0]);
            String right = wire(pair[1]);
            try {
                System.out.println(MediaType.parse(left).equals(MediaType.parse(right)));
            } catch (IllegalArgumentException e) {
                System.out.println("null");
            }
        }
    }
}

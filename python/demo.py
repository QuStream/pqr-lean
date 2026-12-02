"""Run an in-process example; no network or secret provisioning is performed."""

from pqr_auth import Context, PRIME, Receiver, Sender, sample_slot_secrets


def main():
    # Both objects receive the same already-shared secret allocation.  A real
    # integration must establish this resource and its secrecy independently.
    context = Context(bytes.fromhex("00112233445566778899aabbccddeeff"), 0, 1)
    allocation = sample_slot_secrets(3)
    sender, receiver = Sender(context, allocation), Receiver(context, allocation)

    first = sender.prepare(b"PQR authenticated continuation")
    result = receiver.receive(first)
    print(f"First record: {result.status.value}; delivered={result.delivered}")
    repeated = receiver.receive(sender.retry())
    print(f"Identical retry: {repeated.status.value}; delivered={repeated.delivered}")

    # This is a trusted local harness notification, not a network ACK.  A full
    # protocol needs an authenticated confirmation/control path.
    sender.confirm_delivery_trusted(result.sequence)
    second = sender.prepare(b"This record will be altered")
    altered_tag = ((int.from_bytes(second[-16:], "big") + 1) % PRIME).to_bytes(16, "big")
    rejection = receiver.receive(second[:-16] + altered_tag)
    print(f"Changed tag: {rejection.status.value}; suspended={receiver.suspended}")
    later = receiver.receive(second)
    print(f"Later correct record: {later.status.value}")
    print(f"Confirmed next sequence: {receiver.next_sequence}")
    print(f"Secret verifications consumed: {receiver.verifications_used}")
    print("One bad applicable tag intentionally pauses service: this is the availability trade-off.")


if __name__ == "__main__":
    main()

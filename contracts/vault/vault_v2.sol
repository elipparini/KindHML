// Adapted from: https://github.com/fsainas/contracts-verification-benchmark/tree/main/contracts/vault
// mutation: in finalize, transfer amount-1 instead of amount

contract Vault {
    address owner;
    address recovery;
    uint wait_time;

    address receiver;
    int request_time;
    int amount;
    int state;
    // 0 = IDLE
    // 1 = REQ
   
    constructor (address recovery_, int wait_time_) payable {
    	require(msg.sender != recovery_);
      require(wait_time_ >= 0);
        owner = msg.sender;
        recovery = recovery_;
        wait_time = wait_time_;
        state = 0; // IDLE
    }

    function withdraw(address receiver_, int amount_) public {
        require(state == 0); // IDLE
        require(amount_ <= address(this).balance);
        require(msg.sender == owner);

        request_time = block.number;
        amount = amount_;
        receiver = receiver_;
        state = 1; // REQ
    }

    function finalize() public {
        require(state == 1); // REQ
        require(block.number >= request_time + wait_time);
        require(msg.sender == owner);

        state = 0; // IDLE	
        receiver.transfer(amount - 1);
    }

    function cancel() public {
        require(state == 1); // REQ
        require(msg.sender == recovery);
        state = 0; // IDLE
    }
}

// A contract exercising the constructs of the language, for the differential tests.
contract Features {
    int x;
    uint u;
    bool flag;
    address who;
    mapping (address => bool) seen;
    mapping (address => address) next;
    mapping (address => uint) credit;

    constructor(address w, uint u0) payable {
        who = w;
        u = u0;
    }

    function nested(int a, int b) public {
        if (a > b) {
            if (a > 2 * b) { x = a; flag = true; } else { x = b; }
        } else {
            x = x + 1;
            u = u - 1;
            seen[msg.sender] = true;
        }
    }

    function divide(int d) public {
        x = x / d;
        u += x % 2;
    }

    function pay(address to, uint n) public payable {
        require(seen[msg.sender] || msg.value > 0);
        credit[to] += n;
        next[msg.sender] = to;
        if (credit[to] > 3) to.transfer(n);
    }

    function refund() public {
        require(credit[msg.sender] > 0);
        credit[msg.sender] -= 1;
        payable(msg.sender).transfer(1);
    }

    function self() public {
        address(this).transfer(0);
    }
}

// @groundtruth: True
property Trivial { true }

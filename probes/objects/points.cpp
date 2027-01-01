// samples/geometry/points.wax in C++, as people would write it
#include <algorithm>
#include <cmath>
#include <cstdio>
struct Point { double x, y; };
static Point operator+(Point a, Point b) { return {a.x + b.x, a.y + b.y}; }
static Point operator-(Point a, Point b) { return {a.x - b.x, a.y - b.y}; }
static Point operator*(Point p, double f) { return {p.x * f, p.y * f}; }
static double dot(Point a, Point b) { return a.x * b.x + a.y * b.y; }
struct Motion { double at, speed; };
const double STEP = 0.001, SIZE = 10;
static Motion bounced(double at, double speed) {
	if (at < 0) return {-at, -speed};
	if (at > SIZE) return {2 * SIZE - at, -speed};
	return {at, speed};
}
int main() {
	Point center{SIZE / 2, SIZE / 2}, ball{1, 2}, velocity{3, 1};
	double nearest = SIZE * SIZE;
	for (int step = 1; step <= 5000000; step++) {
		Point away = ball - center, pull = Point{-away.y, away.x} * 0.1 - away * 0.2;
		velocity = velocity + pull * STEP;
		Point moved = ball + velocity * STEP;
		Motion across = bounced(moved.x, velocity.x), up = bounced(moved.y, velocity.y);
		ball = {across.at, up.at};
		velocity = {across.speed, up.speed};
		nearest = std::min(nearest, dot(ball - center, ball - center));
	}
	printf("the ball is at %.3f, %.3f\nnearest to the center: %.3f\n", ball.x, ball.y, std::sqrt(nearest));
}

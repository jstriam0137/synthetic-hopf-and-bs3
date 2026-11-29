{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveCover where

-- A loop-valued map on the actual projective plane becomes a pointwise
-- square on its literal sphere cover.  Consequently it kills the actual
-- selected complex Hopf projection.  All free-loop normalizations and
-- hemisphere seams are retained as untruncated paths.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv; compPath→Square)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.S1 as C
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.PlaneCofiber
open import SyntheticGeometry.BS3.Polar.PlaneDoubleCofiber using (line-circle; square-circle; winds-twice)
open import SyntheticGeometry.BS3.Selected.ProjectiveMonodromy using (northmark; southmark; switch; equator-turn)
import SyntheticGeometry.BS3.Selected.ProjectiveDescent as Descent
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Chart
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as Kernel
import SyntheticGeometry.BS3.CircleDoubleCover as Double
import SyntheticGeometry.Cellular.CirclePairing as Pairing
open import SyntheticGeometry.Cellular.TorusCohomology using (loop-at-loop)

private
  variable ℓ : Level
  Q = Square two-point-origin
  line-to-loops : Line ≃ (Kernel.point ≡ Kernel.point)
  line-to-loops = compEquiv line-circle Kernel.loop-circle
  flat-line : (w : Line) → (w ≡ w) ≃ (refl {x = Kernel.point} ≡ refl)
  flat-line w = compEquiv (congEquiv line-to-loops)
    (loop-at-loop (Kernel.K , Kernel.point) (line-to-loops .fst w))
  initial : Q
  initial = square-circle .fst C.base

oriented : (w : Line) → w ≡ w
oriented w = invEq (flat-line w) (flat-line (cover initial) .fst (equator-turn initial))

oriented-turn : (q : Q) → oriented (cover q) ≡ equator-turn q
oriented-turn q = subst (λ q → oriented (cover q) ≡ equator-turn q)
  (secEq square-circle q) (on-circle (invEq square-circle q))
  where
  groupoid-line : isGroupoid Line
  groupoid-line = isOfHLevelRetractFromIso 3 (equivToIso line-circle) C.isGroupoidS¹
  on-circle : (z : C.S¹)
    → oriented (cover (square-circle .fst z)) ≡ equator-turn (square-circle .fst z)
  on-circle C.base = retEq (flat-line (cover initial)) (equator-turn initial)
  on-circle (C.loop i) = isProp→PathP
    {B = λ i → oriented (cover (square-circle .fst (C.loop i)))
      ≡ equator-turn (square-circle .fst (C.loop i))}
    (λ i → groupoid-line (cover (square-circle .fst (C.loop i)))
      (cover (square-circle .fst (C.loop i)))
      (oriented (cover (square-circle .fst (C.loop i))))
      (equator-turn (square-circle .fst (C.loop i))))
    (retEq (flat-line (cover initial)) (equator-turn initial))
    (retEq (flat-line (cover initial)) (equator-turn initial)) i

private
  unbase : (Y : Pointed ℓ) {x y : typ (Ω Y)} (p : x ≡ y) (d : y ≡ y)
    → invEq (loop-at-loop Y x) (loop-at-loop Y y .fst d) ∙ p ≡ p ∙ d
  unbase Y {x} = J (λ y p → (d : y ≡ y)
    → invEq (loop-at-loop Y x) (loop-at-loop Y y .fst d) ∙ p ≡ p ∙ d)
    (λ d → cong (_∙ refl) (retEq (loop-at-loop Y x) d)
      ∙ sym (rUnit d) ∙ lUnit d)

  cancel-last : {A : Type ℓ} {x y z : A} (p : x ≡ y) (q : z ≡ y)
    → (p ∙ sym q) ∙ q ≡ p
  cancel-last p q = sym (assoc p (sym q) q) ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p)

  cancel-middle : {A : Type ℓ} {w x y z : A} (p : w ≡ x) (q : x ≡ y) (r : x ≡ z)
    → (p ∙ q) ∙ (sym q ∙ r) ≡ p ∙ r
  cancel-middle p q r = sym (assoc p q (sym q ∙ r))
    ∙ cong (p ∙_) (assoc q (sym q) r ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r))

  normalized-edges : {A : Type ℓ} {v w z : A} (p : v ≡ w) (d : v ≡ v) (t : v ≡ z)
    → (((sym p ∙ d) ∙ p) ∙ ((sym p ∙ d) ∙ p)) ∙ (sym p ∙ t)
      ≡ sym p ∙ ((d ∙ d) ∙ t)
  normalized-edges {v = v} p d t = sym (assoc k k (sym p ∙ t))
    ∙ cong (k ∙_) (carry t) ∙ carry (d ∙ t)
    ∙ cong (sym p ∙_) (assoc d d t)
    where
    k = (sym p ∙ d) ∙ p
    carry : ∀ {z} (r : v ≡ z) → k ∙ (sym p ∙ r) ≡ sym p ∙ (d ∙ r)
    carry r = cancel-middle (sym p ∙ d) p r ∙ sym (assoc (sym p) d r)

  to-join : {A : Type₀} → S.Susp A → J.join Bool A
  to-join S.north = J.inl true
  to-join S.south = J.inl false
  to-join (S.merid a i) = (J.push true a ∙ sym (J.push false a)) i
  suspension-join : {A : Type₀} → S.Susp A ≃ J.join Bool A
  suspension-join {A} = to-join , subst isEquiv (funExt comparison) (standard .snd)
    where
    standard : S.Susp A ≃ J.join Bool A
    standard = compEquiv S.Susp≃joinBool (isoToEquiv J.join-comm)
    comparison : (z : S.Susp A) → standard .fst z ≡ to-join z
    comparison S.north = refl
    comparison S.south = refl
    comparison (S.merid a i) j =
      cong-∙ (Iso.fun J.join-comm) (sym (J.push a true)) (J.push a false) j i

module LoopTarget (Y : Pointed ℓ) (f : Plane → typ (Ω Y)) where
  module R = Descent.Read f using (pole; equator; radius; hemispheres)
  N = R.pole northmark
  South = R.pole southmark
  n : (q : Q) → N ≡ R.equator (cover q)
  n q = R.radius (northmark , q)
  s : (q : Q) → South ≡ R.equator (cover q)
  s q = R.radius (southmark , q)
  a : N ≡ South
  a = cong R.pole switch

  K : Line → N ≡ N
  K w = invEq (loop-at-loop Y N)
    (loop-at-loop Y (R.equator w) .fst (sym (cong R.equator (oriented w))))

  cross-formula : (q : Q) → n q ∙ sym (s q) ≡ K (cover q) ∙ a
  cross-formula q = isoFunInjective (equivToIso (compPathrEquiv (s q))) _ _
    (cancel-last (n q) (s q) ∙ sym right)
    where
    d = cong R.equator (equator-turn q)
    crossing : K (cover q) ∙ n q ≡ n q ∙ sym d
    crossing = cong (_∙ n q)
      (cong (λ p → invEq (loop-at-loop Y N)
        (loop-at-loop Y (R.equator (cover q)) .fst (sym (cong R.equator p))))
        (oriented-turn q)) ∙ unbase Y (n q) (sym d)
    right : (K (cover q) ∙ a) ∙ s q ≡ n q
    right = sym (assoc (K (cover q)) a (s q))
      ∙ cong (K (cover q) ∙_) (sym (R.hemispheres q))
      ∙ assoc (K (cover q)) (n q) d
      ∙ cong (_∙ d) crossing ∙ cancel-last (n q) d

  through : C.S¹ → N ≡ N
  through z = K (invEq line-circle z)
  g : C.S¹ → N ≡ N
  g z = through z ∙ sym (through C.base)
  g-base : g C.base ≡ refl
  g-base = rCancel (through C.base)
  t : N ≡ South
  t = through C.base ∙ a
  lifted : C.S¹ → Q
  lifted = square-circle .fst

  meridian-twice : (z : C.S¹)
    → n (lifted z) ∙ sym (s (lifted z)) ≡ (g z ∙ g z) ∙ t
  meridian-twice z = cross-formula (lifted z) ∙ cong (_∙ a) read
    ∙ sym (cancel-middle (through (Double.double z)) (sym (through C.base)) a)
    ∙ cong (_∙ t) (Kernel.circle-to-square {Y = typ (Ω Y) , N} g g-base z)
    where
    read : K (cover (lifted z)) ≡ through (Double.double z)
    read = cong K (sym (retEq line-circle (cover (lifted z)))
      ∙ cong (invEq line-circle) (winds-twice z))

  top : S.Susp C.S¹ → J.join Bool Q
  top z = to-join (S.suspFun lifted z)
  read : S.Susp C.S¹ → typ (Ω Y)
  read z = f (two-point-origin , top z)
  read-edge : (z : C.S¹) → cong read (S.merid z) ≡ (g z ∙ g z) ∙ t
  read-edge z = cong-∙ (λ x → f (two-point-origin , x))
    (J.push true (lifted z)) (sym (J.push false (lifted z)))
    ∙ meridian-twice z

  flatmap : typ (Ω Y) → typ (Ω Y)
  flatmap y = sym N ∙ y
  north0 : flatmap N ≡ refl
  north0 = lCancel N
  root-edge : C.S¹ → refl {x = pt Y} ≡ refl
  root-edge z = (sym north0 ∙ cong flatmap (g z)) ∙ north0
  target-path : refl {x = pt Y} ≡ flatmap South
  target-path = sym north0 ∙ cong flatmap t

  root : S.Susp C.S¹ → typ (Ω Y)
  root S.north = refl
  root S.south = refl
  root (S.merid z i) = root-edge z i
  private
    doubled : S.Susp C.S¹ → typ (Ω Y)
    doubled S.north = refl
    doubled S.south = refl
    doubled (S.merid z i) = (root-edge z ∙ root-edge z) i
    double-comparison : (z : S.Susp C.S¹) → doubled z ≡ root z ∙ root z
    double-comparison S.north = rUnit refl
    double-comparison S.south = rUnit refl
    double-comparison (S.merid z i) j = Pairing.sum-square (root-edge z) (root-edge z) i j
    face : (z : C.S¹)
      → (root-edge z ∙ root-edge z) ∙ target-path
        ≡ sym north0 ∙ cong (flatmap ∘ read) (S.merid z)
    face z = normalized-edges north0 (cong flatmap (g z)) (cong flatmap t)
      ∙ cong (sym north0 ∙_) (sym normalized-read)
      where
      normalized-read : cong (flatmap ∘ read) (S.merid z)
        ≡ (cong flatmap (g z) ∙ cong flatmap (g z)) ∙ cong flatmap t
      normalized-read = cong (cong flatmap) (read-edge z)
        ∙ cong-∙ flatmap (g z ∙ g z) t
        ∙ cong (_∙ cong flatmap t) (cong-∙ flatmap (g z) (g z))
    doubled-read : (z : S.Susp C.S¹) → doubled z ≡ flatmap (read z)
    doubled-read S.north = sym north0
    doubled-read S.south = target-path
    doubled-read (S.merid z i) j = compPath→Square (face z) i j

  cover-square-raw : (z : S.Susp C.S¹) → root z ∙ root z ≡ flatmap (read z)
  cover-square-raw z = sym (double-comparison z) ∙ doubled-read z

  private
    circle-to-join : S.Susp C.S¹ ≃ J.join Bool Q
    circle-to-join = compEquiv (isoToEquiv (S.congSuspIso (equivToIso square-circle))) suspension-join
    sphere-chart : S₊ 2 ≃ S.Susp C.S¹
    sphere-chart = compEquiv sphere-to-plane-fiber (invEquiv circle-to-join)
    read-chart : (z : S₊ 2) → read (sphere-chart .fst z) ≡ f (axis-sphere-to-plane z)
    read-chart z = cong (λ w → f (two-point-origin , w))
      (secEq circle-to-join (sphere-to-plane-fiber .fst z))

  sqrt : S₊ 2 → typ (Ω Y)
  sqrt z = root (sphere-chart .fst z)
  sqrt-north : sqrt S.north ≡ refl
  sqrt-north = cong root (retEq circle-to-join S.north)
  cover-square : (z : S₊ 2)
    → sqrt z ∙ sqrt z ≡ flatmap (f (axis-sphere-to-plane z))
  cover-square z = cover-square-raw (sphere-chart .fst z) ∙ cong flatmap (read-chart z)

  projective-hopf-null : (x : S₊ 3)
    → f (axis-sphere-to-plane (Hopf.sphere-eta .fst x)) ≡ f (axis-sphere-to-plane S.north)
  projective-hopf-null x = isoFunInjective (equivToIso (compPathlEquiv (sym N))) _ _
    (sym (cover-square (Hopf.sphere-eta .fst x))
      ∙ Hopf.sphere-pullback-square Y (λ (_ : Unit) → sqrt) (λ _ → sqrt-north) tt x
      ∙ sym (cong₂ _∙_ sqrt-north sqrt-north ∙ sym (rUnit refl))
      ∙ cover-square S.north)


  -- The original selected hemisphere coordinate is kept alongside the
  -- global plane chart, with an explicit complete map comparison.
  private
    top-chart : (z : S₊ 2) → top z ≡ Chart.chart .fst z
    top-chart S.north = refl
    top-chart S.south = refl
    top-chart (S.merid c i) = refl
    selected-read : (z : S₊ 2) → read z ≡ f (Chart.cover z)
    selected-read z = cong (λ w → f (two-point-origin , w)) (top-chart z)

  selected-cover-square : (z : S₊ 2)
    → root z ∙ root z ≡ flatmap (f (Chart.cover z))
  selected-cover-square z = cover-square-raw z ∙ cong flatmap (selected-read z)

  selected-projective-hopf-null : (x : S₊ 3)
    → f (Chart.cover (Hopf.sphere-eta .fst x)) ≡ f (Chart.cover S.north)
  selected-projective-hopf-null x = isoFunInjective (equivToIso (compPathlEquiv (sym N))) _ _
    (sym (selected-cover-square (Hopf.sphere-eta .fst x))
      ∙ Hopf.sphere-pullback-square Y (λ (_ : Unit) → root) (λ _ → refl) tt x
      ∙ rUnit refl ∙ selected-cover-square S.north)

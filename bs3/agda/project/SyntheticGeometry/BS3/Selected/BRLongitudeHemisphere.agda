{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere where

-- The actual BR longitude on a closed semicircle, with all three
-- marked edges and their endpoint equations.  The interval is the
-- ordinary fibrant suspension of Unit; no strict interval is used.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as Jn
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.HopfProjection as Hopf

Interval : Type₀
Interval = S.Susp Unit
interval-contr : isContr Interval
interval-contr .fst = S.north
interval-contr .snd S.north = refl
interval-contr .snd S.south = S.merid tt
interval-contr .snd (S.merid tt i) j = S.merid tt (i ∧ j)

between : (i j : Interval) → i ≡ j
between i j = sym (interval-contr .snd i) ∙ interval-contr .snd j
between-fixed : (i : Interval) → between i i ≡ refl
between-fixed i = isContr→isOfHLevel 2 interval-contr i i (between i i) refl

chamber : Real → Interval → C
chamber k = S.suspFun (λ (_ : Unit) → k)
mirror : Interval → Interval
mirror = S.invSusp
mirror-natural : (k : Real) (i : Interval) → chamber k (mirror i) ≡ S.invSusp (chamber k i)
mirror-natural k S.north = refl
mirror-natural k S.south = refl
mirror-natural k (S.merid tt i) = refl

disk : Jn.join Interval Interval → S.Susp Interval
disk (Jn.inl i) = S.north
disk (Jn.inr j) = S.south
disk (Jn.push i j t) = S.merid j t

angle : C → C → C
angle x y = Hopf.Complex.longitude (negative x) y

upper : (z : C) → angle S.south z ≡ z
upper z = isoFunInjective (equivToIso (Hopf.Complex.H.right C-point)) _ _
  (secEq (Hopf.Complex.H.right C-point) z ∙ sym (unit-right z))

private
  conjugate-negative : (z : C) → conjugate (negative z) ≡ S.invSusp z
  conjugate-negative S.north = refl
  conjugate-negative S.south = refl
  conjugate-negative (S.merid a i) j = S.merid (S.invSusp² a j) (~ i)

lower : (z : C) → angle z S.north ≡ S.invSusp z
lower z = isoFunInjective (equivToIso (Hopf.Complex.H.right (negative z))) _ _
  (secEq (Hopf.Complex.H.right (negative z)) C-point
    ∙ sym (cong (λ w → multiply w (negative z)) (sym (conjugate-negative z))
      ∙ conjugate-inverse (negative z)))

diagonal : (z : C) → angle z z ≡ S.south
diagonal z = isoFunInjective (equivToIso (Hopf.Complex.H.right (negative z))) _ _
  (secEq (Hopf.Complex.H.right (negative z)) z ∙ sym (unit-left z)
    ∙ cong₂ multiply (sym (negative-identity C-point)) (sym (negative-identity z)))

private
  loop-coordinate : (v : C) → (C-point ≡ C-point) ≃ (v ≡ v)
  loop-coordinate v = compEquiv (congEquiv (Hopf.Complex.H.right v))
    (compEquiv (compPathlEquiv (sym (unit-left v))) (compPathrEquiv (unit-left v)))
  propagate : (v : C) → v ≡ v → (z : C) → z ≡ z
  propagate v p z = loop-coordinate z .fst (invEq (loop-coordinate v) p)
  propagate-at : (v : C) (p : v ≡ v) → propagate v p v ≡ p
  propagate-at v p = secEq (loop-coordinate v) p

lower-mark : (s : C) → angle s S.north ≡ S.invSusp s
lower-mark s = lower s ∙ propagate C-point (sym (lower S.south) ∙ upper S.north) (S.invSusp s)

lower-south : lower-mark S.south ≡ upper S.north
lower-south = cong (lower S.south ∙_) (propagate-at C-point (sym (lower S.south) ∙ upper S.north))
  ∙ compPathl-cancel (lower S.south) (upper S.north)

diagonal-mark : (s : C) → angle s s ≡ S.south
diagonal-mark s = diagonal s ∙ (sym (diagonal S.north) ∙ lower-mark S.north)
diagonal-north : diagonal-mark S.north ≡ lower-mark S.north
diagonal-north = compPathl-cancel (diagonal S.north) (lower-mark S.north)

lower-arc : {s : C} (p : S.north ≡ s)
  → cong (angle s) p ∙ diagonal-mark s ≡ lower-mark s ∙ sym (cong S.invSusp p)
lower-arc = J (λ s p → cong (angle s) p ∙ diagonal-mark s
    ≡ lower-mark s ∙ sym (cong S.invSusp p))
  (sym (lUnit (diagonal-mark S.north)) ∙ diagonal-north ∙ rUnit (lower-mark S.north))

upper-arc : {s : C} (p : S.north ≡ s)
  → cong (angle S.south) p ∙ upper s ≡ upper S.north ∙ p
upper-arc = J (λ s p → cong (angle S.south) p ∙ upper s ≡ upper S.north ∙ p)
  (sym (lUnit (upper S.north)) ∙ rUnit (upper S.north))

diagonal-south : diagonal-mark S.south ≡ upper S.south
diagonal-south = invEq (congEquiv (compPathlEquiv (cong (angle S.south) p)))
  (lower-arc p ∙ cong (_∙ p) lower-south ∙ sym (upper-arc p))
  where p = S.merid {A = Real} S.north

data Side : Type₀ where
  upper-side lower-side diagonal-side : Side

module ClosedHalf (k : Real) where
  ch = chamber k

  longitude-lift : (i j : Interval) → angle (ch i) (ch j) ≡ ch j
  longitude-lift i j = cong (λ y → angle (ch y) (ch j)) (between i S.south) ∙ upper (ch j)

  lift-upper : (j : Interval) → longitude-lift S.south j ≡ upper (ch j)
  lift-upper j = cong (_∙ upper (ch j))
      (cong (cong (λ y → angle (ch y) (ch j))) (between-fixed S.south))
    ∙ sym (lUnit (upper (ch j)))

  lift-lower : (i : Interval)
    → (longitude-lift i S.north ∙ cong ch (between S.north (mirror i))) ∙ mirror-natural k i
      ≡ lower-mark (ch i)
  lift-lower i = subst
    (λ i → (longitude-lift i S.north ∙ cong ch (between S.north (mirror i))) ∙ mirror-natural k i
      ≡ lower-mark (ch i)) (between S.south i)
    (cong (λ p → (p ∙ cong ch (between S.north S.north)) ∙ refl) (lift-upper S.north)
      ∙ cong (λ p → (upper S.north ∙ p) ∙ refl) (cong (cong ch) (between-fixed S.north))
      ∙ sym (rUnit (upper S.north ∙ refl)) ∙ sym (rUnit (upper S.north)) ∙ sym lower-south)

  lift-diagonal : (i : Interval)
    → longitude-lift i i ∙ cong ch (between i S.south) ≡ diagonal-mark (ch i)
  lift-diagonal i = subst
    (λ i → longitude-lift i i ∙ cong ch (between i S.south) ≡ diagonal-mark (ch i))
    (between S.south i)
    (cong (_∙ cong ch (between S.south S.south)) (lift-upper S.south)
      ∙ cong (upper S.south ∙_) (cong (cong ch) (between-fixed S.south))
      ∙ sym (rUnit (upper S.south)) ∙ sym diagonal-south)

  Raw = Interval × Interval → C
  edge-point : Side → Interval → Interval × Interval
  edge-point upper-side i = S.south , i
  edge-point lower-side i = i , S.north
  edge-point diagonal-side i = i , i
  edge-value : Side → Interval → C
  edge-value upper-side i = ch i
  edge-value lower-side i = S.invSusp (ch i)
  edge-value diagonal-side i = S.south
  Marking : Raw → Type₀
  Marking f = (side : Side) (i : Interval) → f (edge-point side i) ≡ edge-value side i
  Edges = Σ Raw Marking
  Compatible : Edges → Type₀
  Compatible (f , m) = (m lower-side S.south ≡ m upper-side S.north)
    × ((m diagonal-side S.north ≡ m lower-side S.north)
      × (m diagonal-side S.south ≡ m upper-side S.south))
  compatible-prop : (e : Edges) → isProp (Compatible e)
  compatible-prop (f , m) = isProp× (C-groupoid _ _ _ _)
    (isProp× (C-groupoid _ _ _ _) (C-groupoid _ _ _ _))
  MarkedChart = Σ Edges Compatible

  genuine-labels : Raw
  genuine-labels (i , j) = angle (ch i) (ch j)
  genuine-edges : Marking genuine-labels
  genuine-edges upper-side i = upper (ch i)
  genuine-edges lower-side i = lower-mark (ch i)
  genuine-edges diagonal-side i = diagonal-mark (ch i)
  genuine-chart : MarkedChart
  genuine-chart = (genuine-labels , genuine-edges) , lower-south , diagonal-north , diagonal-south

  hemisphere-labels : Raw
  hemisphere-labels (i , j) = ch j
  hemisphere-edges : Marking hemisphere-labels
  hemisphere-edges upper-side i = refl
  hemisphere-edges lower-side i = cong ch (between S.north (mirror i)) ∙ mirror-natural k i
  hemisphere-edges diagonal-side i = cong ch (between i S.south)
  hemisphere-chart : MarkedChart
  hemisphere-chart = (hemisphere-labels , hemisphere-edges) ,
    (cong (_∙ refl) (cong (cong ch) (between-fixed S.north)) ∙ sym (rUnit refl)) ,
    rUnit (cong ch (between S.north S.south)) , cong (cong ch) (between-fixed S.south)

  relative-chart : genuine-chart ≡ hemisphere-chart
  relative-chart = Σ≡Prop compatible-prop edges-path
    where
    beta : (side : Side) (i : Interval)
      → longitude-lift (edge-point side i .fst) (edge-point side i .snd)
        ∙ hemisphere-edges side i ≡ genuine-edges side i
    beta upper-side i = sym (rUnit (longitude-lift S.south i)) ∙ lift-upper i
    beta lower-side i = assoc (longitude-lift i S.north)
      (cong ch (between S.north (mirror i))) (mirror-natural k i) ∙ lift-lower i
    beta diagonal-side i = lift-diagonal i
    edges-path : (genuine-labels , genuine-edges) ≡ (hemisphere-labels , hemisphere-edges)
    edges-path j = (λ { (i , i′) → longitude-lift i i′ j }) ,
      (λ side i → compPath→Square (beta side i ∙ rUnit (genuine-edges side i)) j)

  longitude-chart : (z : Jn.join Interval Interval)
    → Hopf.Complex.picture (Jn.join→ (negative ∘ ch) ch z)
      ≡ S.suspFun ch (disk z)
  longitude-chart (Jn.inl i) = refl
  longitude-chart (Jn.inr j) = refl
  longitude-chart (Jn.push i j t) h = S.merid (longitude-lift i j h) t

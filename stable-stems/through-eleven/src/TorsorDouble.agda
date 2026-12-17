{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsorDouble where

-- A fibrewise Cayley–Dickson construction. The second quaternion
-- coordinate lives in a torsor, so simultaneous right translation
-- preserves multiplication by path induction, including the mixed cell.
open import Cubical.Foundations.Prelude hiding (_▷_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; secEq; retEq; invEq; compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; rUnit; lUnit)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (north; south)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.BS3.SevenSphereHopf as Seven
import SyntheticGeometry.BS3.JoinDiamond as Diamond
import SyntheticGeometry.BS3.LoopMultiplication as L
import SyntheticGeometry.BS3.QuaternionicImaginaries as Imaginary
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar

Q = S₊ 3

module Over {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  private
    module R where
      multiply = L.multiply B (S₊∙ 3) e
      unit-left = L.unit-left B (S₊∙ 3) e
      unit-right = L.unit-right B (S₊∙ 3) e
      preserves = L.preserves B (S₊∙ 3) e
    module I₃ = Imaginary.Construction B e R.multiply R.unit-left R.unit-right R.preserves
    open I₃ using (negative; conjugate; conjugation)
    loop = fst (fst e)
    back = invEq (fst e)
    infixl 30 _*_
    _*_ = R.multiply

    cancel : {a b c : typ B} (x : a ≡ b) (y : a ≡ c) → x ∙ (sym x ∙ y) ≡ y
    cancel x y = assoc x (sym x) y ∙ cong (_∙ y) (rCancel x) ∙ sym (lUnit y)

  -- No section of the torsor is needed.
  module At (t : typ B) where
    T = pt B ≡ t
    Space = join Q T
    infix 25 _▷_
    _▷_ : Q → T → T
    a ▷ b = loop a ∙ b

    diff : T → T → Q
    diff d b = back (d ∙ sym b)

    unit : (b : T) → north ▷ b ≡ b
    unit b = cong (_∙ b) (snd e) ∙ sym (lUnit b)

    private
      module Mixed (a : Q) (b : T) (c : Q) (d : T) where
        v = diff d b
        s = back (sym (loop c) ∙ (sym (loop a) ∙ loop v))
        f : Q → Q
        f z = a * (c * negative z)
        g : Q → T
        g z = c ▷ (z ▷ b)

        first : f south ≡ a * c
        first = cong (a *_) (R.unit-right c)

        third : g north ≡ c ▷ b
        third = cong (c ▷_) (unit b)

        recover : loop c ∙ loop s ≡ sym (loop a) ∙ loop v
        recover = cong (loop c ∙_) (secEq (fst e) _) ∙ cancel (loop c) _

        second : f s ≡ negative v
        second = cong (a *_) (neg c s) ∙ neg a (c * s) ∙ cong negative
          (cong back (cong (loop a ∙_) (R.preserves c s ∙ recover)
            ∙ cancel (loop a) (loop v)) ∙ retEq (fst e) v)
          where
          open import SyntheticGeometry.BS3.CayleyDickson using (Imaginaroid)
          neg = Imaginaroid.factor-negative I₃.imaginaries

        fourth : g s ≡ conjugate a ▷ d
        fourth = assoc (loop c) (loop s) b ∙ cong (_∙ b) recover
          ∙ sym (assoc (sym (loop a)) (loop v) b)
          ∙ cong₂ _∙_ (sym (conjugation a))
            (cong (_∙ b) (secEq (fst e) (d ∙ sym b))
              ∙ sym (assoc d (sym b) b) ∙ cong (d ∙_) (lCancel b) ∙ sym (rUnit d))

        diamond : Diamond.Shape.Diamond Q T (a * c) (negative v) (c ▷ b) (conjugate a ▷ d)
        diamond = transport (λ i → Diamond.Shape.Diamond Q T (first i) (second i) (third i) (fourth i))
          (Diamond.Image.diamond f g south s north s (Diamond.Suspension.diamond (S₊ 2) s))

        square : Square (push (a * c) (conjugate a ▷ d))
          (sym (push (negative v) (c ▷ b))) (push (a * c) (c ▷ b))
          (sym (push (negative v) (conjugate a ▷ d)))
        square = Diamond.Shape.square Q T _ _ _ _ diamond

    mul : Space → Space → Space
    mul (inl a) (inl c) = inl (a * c)
    mul (inl a) (inr d) = inr (conjugate a ▷ d)
    mul (inr b) (inl c) = inr (c ▷ b)
    mul (inr b) (inr d) = inl (negative (diff d b))
    mul (inl a) (push c d j) = push (a * c) (conjugate a ▷ d) j
    mul (inr b) (push c d j) = push (negative (diff d b)) (c ▷ b) (~ j)
    mul (push a b i) (inl c) = push (a * c) (c ▷ b) i
    mul (push a b i) (inr d) = push (negative (diff d b)) (conjugate a ▷ d) (~ i)
    mul (push a b i) (push c d j) = Mixed.square a b c d i j

    left : (x : Space) → mul (inl north) x ≡ x
    left (inl a) j = inl (R.unit-left a j)
    left (inr b) j = inr (unit b j)
    left (push a b i) j = push (R.unit-left a j) (unit b j) i

    right : (x : Space) → mul x (inl north) ≡ x
    right (inl a) j = inl (R.unit-right a j)
    right (inr b) j = inr (unit b j)
    right (push a b i) j = push (R.unit-right a j) (unit b j) i

  shift : {t u : typ B} → t ≡ u → At.Space t → At.Space u
  shift p (inl a) = inl a
  shift p (inr b) = inr (b ∙ p)
  shift p (push a b i) = push a (b ∙ p) i

  shift-id : {t : typ B} (x : At.Space t) → shift refl x ≡ x
  shift-id (inl a) = refl
  shift-id (inr b) j = inr (rUnit b (~ j))
  shift-id (push a b i) j = push a (rUnit b (~ j)) i

  abstract
    preserves : {t u : typ B} (p : t ≡ u) (x y : At.Space t) →
      shift p (At.mul t x y) ≡ At.mul u (shift p x) (shift p y)
    preserves {t} = J (λ u p → (x y : At.Space t) →
      shift p (At.mul t x y) ≡ At.mul u (shift p x) (shift p y))
      (λ x y → shift-id _ ∙ sym (cong₂ (At.mul t) (shift-id x) (shift-id y)))

  module Fibre = At (pt B)
  β : Q → Fibre.Space → Fibre.Space
  β a = shift (loop a)

  abstract
    identity : (x : Fibre.Space) → β north x ≡ x
    identity x = cong (λ p → shift p x) (snd e) ∙ shift-id x

    action : (a b : Q) (x : Fibre.Space) → β (a * b) x ≡ β b (β a x)
    action a b (inl c) = refl
    action a b (inr d) j = inr ((cong (d ∙_) (R.preserves a b) ∙ assoc d (loop a) (loop b)) j)
    action a b (push c d i) j = push c ((cong (d ∙_) (R.preserves a b) ∙ assoc d (loop a) (loop b)) j) i

    multiplicative : (a : Q) (x y : Fibre.Space) → β a (Fibre.mul x y) ≡ Fibre.mul (β a x) (β a y)
    multiplicative a = preserves (loop a)

  -- The action is trivial on the first join factor. On the second
  -- factor it is the ordinary quaternionic right translation.
  private
    enter : join Q Q → Fibre.Space
    enter = Diamond.Image.map (λ x → x) loop
    leave : Fibre.Space → join Q Q
    leave = Diamond.Image.map (λ x → x) back

    section : (x : join Q Q) → leave (enter x) ≡ x
    section (inl a) = refl
    section (inr b) i = inr (retEq (fst e) b i)
    section (push a b j) i = push a (retEq (fst e) b i) j

    retract : (x : Fibre.Space) → enter (leave x) ≡ x
    retract (inl a) = refl
    retract (inr b) i = inr (secEq (fst e) b i)
    retract (push a b j) i = push a (secEq (fst e) b i) j

  on-join : (a : Q) (x : join Q Q) →
    β a (enter x) ≡ enter (Diamond.Image.map (λ z → z) (λ b → b * a) x)
  on-join a (inl c) = refl
  on-join a (inr d) j = inr (R.preserves d a (~ j))
  on-join a (push c d i) j = push c (R.preserves d a (~ j)) i

  abstract
    coordinates : (Fibre.Space , inl north) ≃∙ S₊∙ 7
    coordinates = compEquiv (isoToEquiv (iso leave enter section retract)) (fst (joinSphereEquiv∙ 3 3))
      , snd (joinSphereEquiv∙ 3 3)

  private
    to = fst (fst coordinates)
    from = invEq (fst coordinates)
    here : from (ptSn 7) ≡ inl north
    here = snd (invEquiv∙ coordinates)

  product : S₊ 7 → S₊ 7 → S₊ 7
  product x y = to (Fibre.mul (from x) (from y))

  rotate : Q → S₊ 7 → S₊ 7
  rotate a x = to (β a (from x))

  abstract
    left : (x : S₊ 7) → product (ptSn 7) x ≡ x
    left x = cong to (cong (λ u → Fibre.mul u (from x)) here ∙ Fibre.left (from x))
      ∙ secEq (fst coordinates) x

    right : (x : S₊ 7) → product x (ptSn 7) ≡ x
    right x = cong to (cong (Fibre.mul (from x)) here ∙ Fibre.right (from x))
      ∙ secEq (fst coordinates) x

    automorphism : (a : Q) (x y : S₊ 7) →
      rotate a (product x y) ≡ product (rotate a x) (rotate a y)
    automorphism a x y = cong to (cong (β a) (retEq (fst coordinates) _)
      ∙ multiplicative a (from x) (from y)
      ∙ sym (cong₂ Fibre.mul (retEq (fst coordinates) _) (retEq (fst coordinates) _)))

    fixes-unit : (a : Q) → rotate a (ptSn 7) ≡ ptSn 7
    fixes-unit a = cong to (cong (β a) here) ∙ snd coordinates

    rotate-unit : (x : S₊ 7) → rotate north x ≡ x
    rotate-unit x = cong to (identity (from x)) ∙ secEq (fst coordinates) x

  module Hopf = Seven.Construction product left right

private module D = Supplements.Construction Polar.agreement
module Octonions = Over D.BS3∙ D.sphere-to-loops

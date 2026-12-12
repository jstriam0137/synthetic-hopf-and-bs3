{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossClutch where

-- Compare the two sphere families on the wedge. In the fiberwise
-- description of the wedge over P × P the parameter is a point
-- of HT. Its value at the marked fiber computes the clutching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Join as J
open import StemSeven.JamesThirdStem using (EtaOnto)
open import CrossLow using (Q∙; Q; o)
open import CrossBase public using (Seven; twice)
import CrossBase

join-equiv : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄} {A : Type ℓ₁} {B : Type ℓ₂} {C : Type ℓ₃} {D : Type ℓ₄} →
  A ≃ C → B ≃ D → J.join A B ≃ J.join C D
join-equiv a b = isoToEquiv (J.Iso→joinIso (equivToIso a) (equivToIso b))

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) (c : isConnected 2 (typ P)) where
  module X = CrossBase.On P e
  open X using (p; module Double)
  HS HT : typ P → typ P → Type ℓ
  HS x y = J.join Q (x ≡ y)
  HT x y = J.join (x ≡ p) (p ≡ y)

  -- Input coordinates are (c,d), in the order used in Double.multiply.
  source : Seven ≃ HS p p
  source = join-equiv (idEquiv Q) (fst e)
  target : Seven ≃ HT p p
  target = join-equiv (fst e) (fst e)

  private
    module Raw {x y : typ P} (r : X.Data x y) where
      module M = X.At r
      s : M.CDomain ≃ HS x y
      s = join-equiv (idEquiv Q) (snd M.D)
      t : M.AB ≃ HT x y
      t = join-equiv (snd M.F) (snd M.G)
      run : HT x y → HS x y → HT x y
      run z w = fst t (M.multiply (invEq t z) (invEq s w))

  section : (x y : typ P) → HT x y → HS x y → HT x y
  section x y = Raw.run (X.choose c x y)

  abstract
    chart : (z w : Seven) → section p p (fst target z) (fst source w)
      ≡ fst target (X.M.multiply z w)
    chart z w = cong (λ r → Raw.run r (fst target z) (fst source w))
      (X.unique-data (X.choose c p p) X.model)
      ∙ cong (fst target) (cong₂ X.M.multiply (retEq target z) (retEq source w))

    clutch : EtaOnto → T.∥ ((z w : Seven) →
      section p p (fst target (twice z)) (fst source (twice w))
      ≡ fst target (Double.multiply (twice z) (twice w))) ∥₁
    clutch eta = T.map (λ h z w → chart (twice z) (twice w) ∙ cong (fst target) (h z w))
      (X.base eta)

  private
    origin : (w : Seven) → X.M.multiply (J.inl o) w ≡ w
    origin (J.inl a) i = J.inl (X.left X.center X.marked a i)
    origin (J.inr b) i = J.inr (X.left X.center X.marked b i)
    origin (J.push a b j) i =
      J.push (X.left X.center X.marked a i) (X.left X.center X.marked b i) j

    good : (x y : typ P) → HT x y → Type ℓ
    good x y z = isEquiv (section x y z)

    initial : good p p (fst target (J.inl o))
    initial = subst isEquiv (funExt λ w →
      cong (fst target) (sym (origin (invEq source w)))
      ∙ sym (chart (J.inl o) (invEq source w))
      ∙ cong (section p p (fst target (J.inl o))) (secEq source w))
      (snd (compEquiv (invEquiv source) target))

    on-line : (z : Seven) → good p p (fst target z)
    on-line (J.inl a) = subst (λ u → good p p (fst target u))
      (J.push o o ∙ sym (J.push a o)) initial
    on-line (J.inr b) = subst (λ u → good p p (fst target u)) (J.push o b) initial
    on-line (J.push a b i) = isProp→PathP
      (λ j → isPropIsEquiv (section p p (fst target (J.push a b j))))
      (on-line (J.inl a)) (on-line (J.inr b)) i

  abstract
    equivalence : (x y : typ P) (z : HT x y) → isEquiv (section x y z)
    equivalence x y = Tr.rec prop (λ a → Tr.rec prop
      (λ b → subst2 (λ u v → (z : HT u v) → good u v z) a b
        (λ z → subst (good p p) (secEq target z) (on-line (invEq target z))))
      (fst (isConnectedPath 1 c p y))) (fst (isConnectedPath 1 c p x))
      where
      prop : isProp ((z : HT x y) → good x y z)
      prop f g = funExt λ z → isPropIsEquiv _ (f z) (g z)

  comparison : (x y : typ P) → HT x y → HS x y ≃ HT x y
  comparison x y z = section x y z , equivalence x y z

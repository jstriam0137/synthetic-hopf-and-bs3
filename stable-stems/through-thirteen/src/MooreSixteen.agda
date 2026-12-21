{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreSixteen where

-- The Moore space with cells in degrees 16 and 17 has trivial
-- π₁₇. In degree 19 every class comes from its bottom sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int using (pos; ·Comm; ·suc→0)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isInIm; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StableStems.ClassicalLow using (first) renaming (degree to integral)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem)
open import HigherStems.ScalarComposition using (target-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import CellObstruction using (pointed)
import SixthMoore
import ConeEdge
open IsGroupHom

module M = SixthMoore.At 1
open M using (X; d)
private
  c : isConnectedFun 16 (fst d)
  c = isConnectedFunCancel' (fst d) (λ _ → tt) 16
    (isConnected→isConnectedFun _ (sphereConnected 16))
    (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 (sphereConnected 16)))
module C = ConeEdge.At 16 15 d (sphereConnected 16) c

private
  module A = C.In 15 (14 , refl)
  module B = C.In 17 (12 , refl)
  G = Stem.G 0 14
  H = Stem.G 1 13
  s = fst (Stem.step 0 13)
  t = fst (Stem.step 1 12)
  i = π'∘∙Hom 16 d
  K = Stem.G 2 12
  r = fst (Stem.step 2 11)

  abstract
    base : (z : fst (Stem.G 0 13)) → fst A.u (fst s z) ≡ pos 3 ℤ[ G ]· fst s z
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 3

    cancel : {V : Group₀} (e : GroupEquiv V ℤGroup) (z : fst V) →
      pos 3 ℤ[ V ]· z ≡ GroupStr.1g (snd V) → z ≡ GroupStr.1g (snd V)
    cancel {V} e z p = sym (retEq (fst e) z) ∙ cong (invEq (fst e)) (value ∙ sym (pres1 (snd f)))
      ∙ retEq (fst e) (GroupStr.1g (snd V))
      where
      f : Cubical.Algebra.Group.Morphisms.GroupHom V ℤGroup
      f = GroupEquiv→GroupHom e
      value : fst f z ≡ pos 0
      value = ·suc→0 (fst f z) 2 (·Comm (fst f z) (pos 3) ∙ ℤ·≡· (pos 3) (fst f z)
        ∙ sym (homPresℤ· f z (pos 3)) ∙ cong (fst f) p ∙ pres1 (snd f))

    inj : isInjective A.u
    inj z p = cancel (integral 14) z (cong (pos 3 ℤ[ G ]·_) (sym (secEq s z)) ∙ sym (base (invEq s z))
        ∙ cong (fst A.u) (secEq s z) ∙ p)

    acts : (z : fst (Stem.G 1 12)) → fst i (fst t z) ≡ fst t z
    acts = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 3
      ∙ cong (GroupStr._·_ (snd H) (fst t ST.∣ g ∣₂)) (Chart.period 1 H (first 13) (fst t ST.∣ g ∣₂))
      ∙ GroupStr.·IdR (snd H) (fst t ST.∣ g ∣₂)

    acts-two : (z : fst (Stem.G 2 11)) → fst B.u (fst r z) ≡ fst r z
    acts-two = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 3
      ∙ cong (GroupStr._·_ (snd K) (fst r ST.∣ g ∣₂)) (Chart.period 1 K (second-stem 12) (fst r ST.∣ g ∣₂))
      ∙ GroupStr.·IdR (snd K) (fst r ST.∣ g ∣₂)

    faithful : isInjective B.u
    faithful v p = sym (secEq r v) ∙ sym (acts-two (invEq r v)) ∙ cong (fst B.u) (secEq r v) ∙ p

    complex : (v : fst H) → fst (C.L.A→B 16) (fst i v) ≡ 1π' 17
    complex = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      pointed (C.j ∘∙ (d ∘∙ g)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst g z))) ∣₁

    killed : (v : fst H) → fst (C.L.A→B 16) v ≡ 1π' 17
    killed v = cong (fst (C.L.A→B 16)) (sym (secEq t v) ∙ sym (acts (invEq t v)))
      ∙ complex (fst t (invEq t v))

abstract
  seventeen : isContr (fst (π'Gr 16 X))
  seventeen = 1π' 17 , λ x → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (killed v) ∙ t })
    (A.lifts inj x)

  nineteen : isSurjective (C.L.A→B 18)
  nineteen = B.lifts faithful

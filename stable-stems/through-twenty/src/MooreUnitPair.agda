{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitPair where

-- Reduce the comparison of the two Moore maps to a null or a shifted class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int using (pos; ·Comm; ·suc→0)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StableStems.ClassicalLow using (first; first-at-one) renaming (degree to integral)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (target-degree)
import ConeEdge
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import LowMooreAdjoint using (S)
open import SuspendedEtaChain using (η₃)
open import LoopSquareNatural using (loop-ext)
private η = Stem.suspend 1 η₃
open import LowMoore using (module Space)
open import SuspendedCofiber using (module Exactness)
open Exactness using (module Factor)
open import LoopSquare using (module On)
open IsGroupHom
open ST using (∣_∣₂)

module Base = Space 10 2
open Base public using (M; bottom; top; degree)
u = toSuspPointed M
doubled = On.square (S M) ∘∙ u
switch = (bottom ∘∙ η 8) ∘∙ top
Null = ∣ doubled ∣₂ ≡ ∣ const∙ M (Ω (S M)) ∣₂
Shift = ∣ doubled ∣₂ ≡ ∣ u ∘∙ switch ∣₂

private
  c : isConnectedFun 11 (fst degree)
  c = isConnectedFunCancel' (fst degree) (λ _ → tt) 11
    (isConnected→isConnectedFun _ (sphereConnected 11))
    (isConnected→isConnectedFun _ (isConnectedSubtr 11 1 (sphereConnected 11)))
  module C = ConeEdge.At 11 10 degree (sphereConnected 11) c
  module A = C.In 10 (9 , refl)
  G = Stem.G 0 9
  s = fst (Stem.step 0 8)
  abstract
    base : (z : fst (Stem.G 0 8)) → fst A.u (fst s z) ≡ pos 2 ℤ[ G ]· fst s z
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 2

    cancel : {V : Group₀} (e : GroupEquiv V ℤGroup) (z : fst V) →
      pos 2 ℤ[ V ]· z ≡ GroupStr.1g (snd V) → z ≡ GroupStr.1g (snd V)
    cancel {V} e z p = sym (retEq (fst e) z) ∙ cong (invEq (fst e)) (value ∙ sym (pres1 (snd f)))
      ∙ retEq (fst e) (GroupStr.1g (snd V))
      where
      f : Cubical.Algebra.Group.Morphisms.GroupHom V ℤGroup
      f = GroupEquiv→GroupHom e
      value : fst f z ≡ pos 0
      value = ·suc→0 (fst f z) 1 (·Comm (fst f z) (pos 2) ∙ ℤ·≡· (pos 2) (fst f z)
        ∙ sym (homPresℤ· f z (pos 2)) ∙ cong (fst f) p ∙ pres1 (snd f))

    inj : isInjective A.u
    inj z p = cancel (integral 9) z (cong (pos 2 ℤ[ G ]·_) (sym (secEq s z)) ∙ sym (base (invEq s z))
        ∙ cong (fst A.u) (secEq s z) ∙ p)

    connected : isConnected 12 (typ M)
    connected = isConnectedCofib 10 {f = fst degree} c

    off : ∣ doubled ∘∙ bottom ∣₂ ≡ 1π' 11
    off = cong ∣_∣₂ (∘∙-assoc (On.square (S M)) u bottom) ∙ On.doubles (S M) 10 ∣ u ∘∙ bottom ∣₂
      ∙ Base.Into.obstruction (Ω (S M)) _ T.∣ ∣ u ∣₂ , refl ∣₁

    lifts : (x : fst (π'Gr 11 (Ω (S M)))) →
      T.∥ Σ[ v ∈ fst (Stem.G 1 8) ] fst (π'∘∙Hom 11 u) (fst (C.L.A→B 11) v) ≡ x ∥₁
    lifts x = T.rec T.squash₁ (λ { (v , t) →
      T.map (λ { (b , e) → b , cong (fst (π'∘∙Hom 11 u)) e ∙ t }) (A.lifts inj v) })
      (post-surjective 11 u (isConnectedFunSubtr 13 9 _ (isConnectedσ 10 {A = M} connected)) x)

    cases : (v : fst (Stem.G 1 8)) → (v ≡ 1π' 12) ⊎ (v ≡ ∣ η 8 ∣₂)
    cases v = let e = fst (first 8) in subst (λ y → (y ≡ 1π' 12) ⊎ (y ≡ ∣ η 8 ∣₂)) (secEq e v)
      (ℤ/2-elim {A = λ i → (fst e i ≡ 1π' 12) ⊎ (fst e i ≡ ∣ η 8 ∣₂)}
        (inl (pres1 (snd (first 8)))) (inr (first-at-one 8)) (invEq e v))

abstract
  alternatives : T.∥ Null ⊎ Shift ∥₁
  alternatives = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , q) →
    Sum.rec (λ r → inl (sym t ∙ cong (ST.map (_∘∙ top)) (sym q
      ∙ cong read r ∙ cong (fst (π'∘∙Hom 11 u)) (pres1 (snd (C.L.A→B 11)))
      ∙ pres1 (snd (π'∘∙Hom 11 u))) ∙ cong ∣_∣₂ (loop-ext λ _ → refl)))
      (λ r → inr (sym t ∙ cong (ST.map (_∘∙ top)) (sym q ∙ cong read r)
        ∙ cong ∣_∣₂ (∘∙-assoc u (bottom ∘∙ η 8) top))) (cases w) }) (lifts ∣ v ∣₂) })
    (Factor.through-top degree doubled off)
    where read : fst (Stem.G 1 8) → fst (π'Gr 11 (Ω (S M)))
          read v = fst (π'∘∙Hom 11 u) (fst (C.L.A→B 11) v)

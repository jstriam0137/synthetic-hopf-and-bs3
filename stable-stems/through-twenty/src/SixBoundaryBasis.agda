{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixBoundaryBasis where

-- A boundary representative spans the entire unstable group π₁₁(S⁶).
-- We need no sign convention or choice of a particular generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (fiber; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import SevenFibreHopf using (module Source; James)
open import LoopSquareNatural using (loop-ext)
import LoopFibreClasses as K
open ST using (∣_∣₂)

e : S₊∙ 11 →∙ Ω (Ω (S₊∙ 13))
e = Ω→ (toSuspPointed (S₊∙ 12)) ∘∙ toSuspPointed (S₊∙ 11)

unit = toSuspPointed (S₊∙ 10)
triple = Ω→ e ∘∙ unit
A = π'Gr 10 (S₊∙ 6)
I₁₁ = π'Gr 10 (S₊∙ 11)
id₁₁ = ∣ idfun∙ (S₊∙ 11) ∣₂
Spans : fst A → Type₀
Spans a = (x : fst A) → T.∥ Σ[ n ∈ ℤ ] n ℤ[ A ]· a ≡ x ∥₁

abstract
  connected-e : isConnectedFun 22 (fst e)
  connected-e = isConnectedComp _ _ 22
    (isConnectedΩ→ 22 (toSuspPointed (S₊∙ 12))
      (isConnectedFunSubtr 23 1 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
    (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11))

  connected-triple : isConnectedFun 20 (fst triple)
  connected-triple = isConnectedComp _ _ 20
    (isConnectedΩ→ 20 e (isConnectedFunSubtr 21 1 _ connected-e))
    (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10))

  recover : {Z : Pointed₀} → Dimension ℓ-zero 19 (typ Z)
    → (r : Z →∙ Ω (Ω (Ω (S₊∙ 13)))) →
    T.∥ Σ[ g ∈ (Z →∙ S₊∙ 10) ] ∣ Ω→ e ∘∙ (unit ∘∙ g) ∣₂ ≡ ∣ r ∣₂ ∥₁
  recover {Z} dim r = T.rec T.squash₁ (λ a → Tr.rec T.squash₁ (λ q →
    T.∣ ((λ x → fst (a x)) , q) , cong ∣_∣₂ (loop-ext (λ x → snd (a x))) ∣₁)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (sphereConnected 10)) (fst (a (pt Z))) _)))
    (dim (λ x → fiber (fst triple) (fst r x)) (λ x → connected-triple _))

  degree : (x : fst I₁₁) → Σ[ n ∈ ℤ ] n ℤ[ I₁₁ ]· id₁₁ ≡ x
  degree x = z , cong (z ℤ[ I₁₁ ]·_) (sym (degree-basis-at-one 10))
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom (degree-basis 10)) (pos 1) z)
    ∙ cong (fst (fst (degree-basis 10))) (rUnitℤ·ℤ z) ∙ secEq (fst (degree-basis 10)) x
    where
    z : ℤ
    z = invEq (fst (degree-basis 10)) x

module Over (h : James) (j : S₊∙ 6 →∙ fiber∙ h)
  (c : isConnected 7 (typ (fiber∙ h))) (cj : isConnectedFun 17 (fst j)) where
  d = boundary h
  m = π'∘∙Hom 10 j
  n = π'∘∙Hom 10 e
  f = π'∘∙Hom 10 d
  Mark : (S₊∙ 11 →∙ S₊∙ 6) → Type₀
  Mark v = ∣ j ∘∙ v ∣₂ ≡ ∣ d ∘∙ e ∣₂

  abstract
    choose : T.∥ Σ[ v ∈ (S₊∙ 11 →∙ S₊∙ 6) ] Mark v ∥₁
    choose = T.rec T.squash₁ (λ { (v , q) → T.map (λ { (w , t) → w , cong (fst m) t ∙ q }) (repr v) })
      (post-surjective 10 j (isConnectedFunSubtr 12 5 _ cj) ∣ d ∘∙ e ∣₂)
      where
      repr : (x : fst A) → T.∥ Σ[ w ∈ (S₊∙ 11 →∙ S₊∙ 6) ] ∣ w ∣₂ ≡ x ∥₁
      repr = ST.elim (λ _ → isProp→isSet T.squash₁) (λ w → T.∣ w , refl ∣₁)

    spans : isContr (π' 12 (S₊∙ 7)) → (v : S₊∙ 11 →∙ S₊∙ 6) → Mark v → Spans ∣ v ∣₂
    spans gap v mark = ST.elim (λ _ → isProp→isSet T.squash₁) λ w →
      T.rec T.squash₁ (λ { (u , p) → T.map (λ { (x , q) → fst (degree x) ,
        isInjective→isMono m (post-injective 10 j (isConnectedFunSubtr 13 4 _ cj))
          (formula (fst (degree x)) ∙ cong (fst f) (cong (fst n) (snd (degree x)) ∙ q) ∙ p)
        }) (post-surjective 10 e (isConnectedFunSubtr 12 10 _ connected-e) ∣ u ∣₂) })
        (K.factors h (isConnectedSubtr 3 4 c) (j ∘∙ w) (isContr→isProp quiet _ _))
      where
      quiet : isContr (π' 11 (Ω (S₊∙ 7)))
      quiet = isOfHLevelRetractFromIso 0 (fst (Source.adj 10)) gap
      formula : (z : ℤ) → fst m (z ℤ[ A ]· ∣ v ∣₂) ≡ fst f (fst n (z ℤ[ I₁₁ ]· id₁₁))
      formula z = homPresℤ· m ∣ v ∣₂ z
        ∙ cong (z ℤ[ π'Gr 10 (fiber∙ h) ]·_) (mark ∙ cong (fst f) (sym (cong ∣_∣₂ (∘∙-idˡ e))))
        ∙ sym (homPresℤ· f (fst n id₁₁) z) ∙ cong (fst f) (sym (homPresℤ· n id₁₁ z))

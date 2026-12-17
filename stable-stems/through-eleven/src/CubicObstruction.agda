{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicObstruction where

-- The only possible mixed obstruction in degree fifteen has
-- coefficient four. Descend it from the global comparison on ΩS⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import Cubical.Functions.Embedding
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1-hom; isHomogeneousEM; isConnectedEM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as CG
open import FibreCohomology using (assemble)
open import FibrewiseEmbedding using (sections)
open import FiveRestriction using (U)
open import SevenRestriction using (V)
open import CubicColumn using (Map; Agreement; quad; module SR; module Coefficient; module On)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited; sphere)
import FibreObstruction
import LoopSphereClasses

module Domain = LoopSphereClasses.At 2
  (isConnectedFunSubtr 6 2 _ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4)))

module At (h : Map) (agree : Agreement h) (A : AbGroup ℓ-zero) where
  private
    module E = SR.Extend A 16
    module C = Coefficient h agree A
    X = S₊∙ 4
    Y = EM A
    q = quad A
    Z = Y 16
    z = pt (EM∙ A 16)
    F = fiber (fst h) refl
    B : V → Type₀
    B v = fiber (fst h) v → Z
    K : (v : V) → (S₊ 4 → Z) → B v
    K v f w = E.extend f (fst w)
    D : (v : V) → B v → B v
    D v f w = q 16 (f w)

    e = Iso-EM-ΩEM+1 {G = A} 16

    add : (n : ℕ) (x : Y (suc n)) →
      Iso.fun (Iso-EM-ΩEM+1 {G = A} (suc n)) (q (suc n) x) ≡
      cong (q (suc (suc n))) (Iso.fun (Iso-EM-ΩEM+1 {G = A} (suc n)) x)
    add n x = sym (CG.cong₂+₂ n p (cong₂ plus p (cong₂ plus p p))
      ∙ cong (p ∙_) (CG.cong₂+₂ n p (cong₂ plus p p)
        ∙ cong (p ∙_) (CG.cong₂+₂ n p p ∙ sym (EM→ΩEM+1-hom (suc n) x x))
        ∙ sym (EM→ΩEM+1-hom (suc n) x _))
      ∙ sym (EM→ΩEM+1-hom (suc n) x _))
      where
      plus = CG._+ₖ_ {G = A} {n = suc (suc n)}
      p = Iso.fun (Iso-EM-ΩEM+1 {G = A} (suc n)) x

    read : (f : typ X → Z) → E.read (q 16 ∘ f) ≡ q 17 ∘ E.read f
    read f i north = pt (EM∙ A 17)
    read f i south = pt (EM∙ A 17)
    read f i (merid x j) = add 15 (f x) i j

    natural : (f : typ X → Z) (w : U) → E.extend (q 16 ∘ f) w ≡ q 16 (E.extend f w)
    natural f w = isoFunInjective e _ _ (Iso.sec e _
      ∙ cong₂ _∙_ (cong (λ r → cong r w) (read f)) (add 15 (f (pt X)))
      ∙ sym (cong-∙ (q 17) (cong (E.read f) w) (Iso.fun e (f (pt X))))
      ∙ cong (cong (q 17)) (sym (Iso.sec e (cong (E.read f) w ∙ Iso.fun e (f (pt X)))))
      ∙ sym (add 15 (E.extend f w)))

    abstract
      paths : (f : U → Z) (p r : f ≡ f) → T.∥ p ≡ r ∥₁
      paths f p r = T.map (isoFunInjective i p r) (Iso.fun S.PathIdTrunc₀Iso
        (isContr→isProp (Domain.On.away A 3 2 0 refl) S.∣ Iso.fun i p ∣₂ S.∣ Iso.fun i r ∣₂))
        where
        P : U → Type₀
        P y = f y ≡ f y
        move : (λ (_ : U) → Y 15) ≡ P
        move = funExt λ y → isoToPath (Iso-EM-ΩEM+1 {G = A} 15)
          ∙ cong (λ W → typ (Ω W)) (isHomogeneousEM {G = A} 16 (f y))
        i : Iso (f ≡ f) (U → Y 15)
        i = compIso (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))
          (equivToIso (pathToEquiv (cong (λ H → (x : U) → H x) (sym move))))

      quiet : (x : V → S₊ 4 → Z) (p r : sections K x ≡ sections K x) → T.∥ p ≡ r ∥₁
      quiet x p r = T.map (isoFunInjective ei p r) (paths _ _ _)
        where
        a : Iso ((v : V) → B v) (U → Z)
        a = assemble {Y = Z} (fst h)
        ei : Iso (sections K x ≡ sections K x) (Iso.fun a (sections K x) ≡ Iso.fun a (sections K x))
        ei = equivToIso (cong (Iso.fun a) , Cubical.Functions.Embedding.iso→isEmbedding a (sections K x) (sections K x))

  module Using (j : S₊ 4 → F) (t : (x : S₊ 4) → fst (j x) ≡ toSusp X x)
    (cj : isConnectedFun 8 j) where
    private
      a : S₊ 4 → Z
      a _ = z
      r : B refl → S₊ 4 → Z
      r f x = f (j x)
      ret : (x : S₊ 4 → Z) → r (K refl x) ≡ x
      ret x = funExt λ i → cong (E.extend x) (t i) ∙ E.letter x i
      module L = FibreObstruction.Over 9 B
        (isConnectedSubtr 11 2 (isConnectedPath 13 (sphereConnected 13) _ _)) K
        (q 16 ∘_) D (λ v f → funExt λ y → natural f (fst y))
        (λ f g p → C.kernel f g (cong (Iso.fun (assemble {Y = Z} (fst h))) p))
        quiet refl r ret
        (isOfHLevelPrecomposeConnected 10 8 (λ _ → Z , hLevelEM A 16) j cj) a
      start : K refl a ≡ (λ _ → z)
      start = funExt λ w → On.Constant.constant A 16 z (fst w)
      e' = Iso-EM-ΩEM+1 {G = A} 15
      loop : (F → Y 15) → (λ (_ : F) → z) ≡ (λ _ → z)
      loop t = funExt λ x → Iso.fun e' (t x)
      readback : ((λ (_ : F) → z) ≡ (λ _ → z)) → F → Y 15
      readback p x = Iso.inv e' (funExt⁻ p x)
      read-loop : (f : F → Y 15) → readback (cong (D refl) (loop f)) ≡ q 15 ∘ f
      read-loop f = funExt λ x → cong (Iso.inv e') (sym (add 14 (f x))) ∙ Iso.ret e' _

      restrict-loop : (S₊ 4 → Y 15) → (λ (_ : S₊ 4) → z) ≡ (λ _ → z)
      restrict-loop w i x = q 16 (Iso.fun e' (w x) i)

      Goal : B refl → Type₀
      Goal b = (u v : b ≡ b) → cong (r ∘ D refl) u ≡ cong (r ∘ D refl) v →
        T.∥ cong (D refl) u ≡ cong (D refl) v ∥₁

    abstract
      null : (f : F → Y 15) → T.∥ (q 15 ∘ f) ≡ (λ _ → pt (EM∙ A 15)) ∥₁
      null f = T.rec T.squash₁ (λ p → T.map
        (λ q → sym (read-loop f) ∙ cong readback q ∙ read-loop (λ _ → pt (EM∙ A 15)))
        (subst Goal start L.reduce (loop f) (loop (λ _ → pt (EM∙ A 15)))
          (cong restrict-loop (funExt p))))
        (sphere 4 (λ x → f (j x) ≡ pt (EM∙ A 15)) λ x →
          isConnectedSubtr 5 10 (isConnectedPath 15 (isConnectedEM {G' = A} 15) _ _))

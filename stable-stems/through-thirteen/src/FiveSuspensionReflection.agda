{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveSuspensionReflection where

-- Evaluate James words from right to left by a based family of
-- self-maps. The unit law in James requires no associativity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (uaβ)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (merid; toSuspPointed)
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EvaluationFive using (X; End; ev; module F; realize; twice)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

module Degree (n : ℕ) where
  G = π'Gr (suc n) X
  E₄ = suspMapπ'Hom {A = S₊∙ 4} n
  E₅ = suspMapπ'Hom {A = X} (suc n)

  private
    module Y = GroupStr (snd G)
    conn = isConnectedSubtr 2 4 (sphereConnected 5)
    code = JL.Code X conn
    σ = toSuspPointed X
    meridian : (x : S₊ 5) (w : W.James X) → subst code (merid x) w ≡ x W.∷ w
    meridian x w = uaβ (_ , JL.isEquiv∷ X conn x) w

    abstract
      singleton : (x : S₊ 5) → fst (JL.ΩΣ≃J X conn) (fst σ x) ≡ x W.∷ W.[]
      singleton x = substComposite code (merid x) (sym (merid (ptSn 5))) W.[]
        ∙ cong (subst code (sym (merid (ptSn 5)))) (meridian x W.[]
          ∙ W.unit (x W.∷ W.[]) ∙ sym (meridian (ptSn 5) _))
        ∙ transport⁻Transport (cong code (merid (ptSn 5))) _

      forget : (a b : S₊∙ (suc (suc n)) →∙ X) → ((z : S₊ (suc (suc n))) → fst a z ≡ fst b z) →
        ∣ a ∣₂ ≡ ∣ b ∣₂
      forget a b p = let v = p (ptSn (suc (suc n)))
                         w = v ∙ snd b
        in Tr.rec (ST.squash₂ _ _) (λ r → cong ∣_∣₂
          (ΣPathP (funExt p , (r ◁ λ i → compPath-filler' v (snd b) (~ i)))))
          (fst (isConnectedPath 1 (isConnectedPath 2
            (isConnectedSubtr 3 3 (sphereConnected 5)) (fst a (ptSn (suc (suc n)))) (ptSn 5))
            (snd a) w))

      adjoint-kernel : (x : fst G) → isInKer E₅ x → isInKer (π'∘∙Hom (suc n) σ) x
      adjoint-kernel x p = sym (Iso.ret adj (fst (π'∘∙Hom (suc n) σ) x)) ∙ cong (Iso.inv adj)
        (sym (square x) ∙ p ∙ sym (pres1 (snd E₅)) ∙ square (1π' (suc (suc n))))
        ∙ Iso.ret adj (fst (π'∘∙Hom (suc n) σ) (1π' (suc (suc n)))) ∙ pres1 (snd (π'∘∙Hom (suc n) σ))
        where
        adj : Iso (π' (suc (suc n)) (Ω (S₊∙ 6))) (π' (suc (suc (suc n))) (S₊∙ 6))
        adj = ST.setTruncIso (botᵣIso {A = X} (suc (suc n)))
        square : (y : fst G) → fst E₅ y ≡ Iso.fun adj (fst (π'∘∙Hom (suc n) σ) y)
        square = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (bot□ {A = X} (suc n) u)

    module Eval (v : X →∙ End) where
      read : W.James X → S₊ 5
      read W.[] = pt X
      read (x W.∷ w) = fst v x (read w)
      read (W.unit w i) = snd v (~ i) (read w)

      r : Ω (S₊∙ 6) →∙ X
      r = (λ x → read (fst (JL.ΩΣ≃J X conn) x)) , refl

      abstract
        vanishes : (u : S₊∙ (suc (suc n)) →∙ X) → isInKer E₅ ∣ u ∣₂ →
          ∣ (ev ∘∙ v) ∘∙ u ∣₂ ≡ 1π' (suc (suc n))
        vanishes u z = forget ((ev ∘∙ v) ∘∙ u) (r ∘∙ (σ ∘∙ u))
          (λ x → cong read (sym (singleton (fst u x))))
          ∙ cong (fst (π'∘∙Hom (suc n) r)) (adjoint-kernel ∣ u ∣₂ z) ∙ pres1 (snd (π'∘∙Hom (suc n) r))

    module On (u : S₊∙ (suc n) →∙ S₊∙ 4) (p : isInKer E₅ (fst E₄ ∣ u ∣₂)) where
      by = Pre.With.At.by u X
      abstract
        kill : (x : π' 5 End) → fst (F.A→B 4) x ≡ twice →
          pos 2 ℤ[ G ]· fst E₄ ∣ u ∣₂ ≡ 1π' (suc (suc n))
        kill = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
          λ v t → cong (pos 2 ℤ[ G ]·_) (sym (forget ((idfun∙ X) ∘∙ suspMap n u)
            (suspMap n u) (λ _ → refl)))
            ∙ sym (homPresℤ· by ∣ idfun∙ X ∣₂ (pos 2))
            ∙ cong (fst by) (sym t) ∙ Eval.vanishes v (suspMap n u) p

  abstract
    kernel : (x : π' (suc n) (S₊∙ 4)) → isInKer E₅ (fst E₄ x) →
      pos 2 ℤ[ G ]· fst E₄ x ≡ 1π' (suc (suc n))
    kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ u p → T.rec (ST.squash₂ _ _) (λ { (v , t) → On.kill u p v t }) realize

    odd : (k : ℕ) (x : π' (suc n) (S₊∙ 4)) → pos (suc (k · 2)) ℤ[ G ]· fst E₄ x ≡ 1π' (suc (suc n)) →
      isInKer E₅ (fst E₄ x) → fst E₄ x ≡ 1π' (suc (suc n))
    odd k x t p = sym (Y.·IdR (fst E₄ x)) ∙ cong (fst E₄ x Y.·_)
      (sym (multiply G (fst E₄ x) k 2 ∙ cong (pos k ℤ[ G ]·_) (kernel x p) ∙ rUnitℤ· G (pos k))) ∙ t

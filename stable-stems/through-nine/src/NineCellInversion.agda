{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellInversion where

-- Loop reversal acts on the fifth divided power by minus one.
-- Work integrally so that each small incidence number can be cancelled.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Data.Int using (pos; abs; ·lCancel; ℤ)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn→ΩKn+1-ₖ; Kn→ΩKn+10ₖ; Iso-Kn-ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗ; -ₕDistₗᵣ)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (Integral; D₁; D₄; D₅; encode; eighth; tenth)
open import StemSeven.MiddleCoordinates using (D₂; D₃; degree-four; degree-six)
open import StemSeven.JamesPowers using (mul; square; third; fourth; fifth; quintic)
import JamesThreeLetterProduct as J
import StemSeven.LineInversion as Line

σ = toSuspPointed (S₊∙ 2)
extend : {A : Type₀} → isOfHLevel 4 A → Iso (L → A) (S₊ 2 → A)
extend {A} h = elim.isIsoPrecompose (fst σ) 4 (λ _ → A , h) (isConnectedσ 1 (sphereConnected 2))

abstract
  reverses : (f : L → coHomK 2) → f (fst σ (pt (S₊∙ 2))) ≡ 0ₖ 2 →
    (x : L) → f (sym x) ≡ -ₖ f x
  reverses f p = funExt⁻ (isoFunInjective (extend (Tr.isOfHLevelTrunc 4))
    (f ∘ sym) (-ₖ_ ∘ f) (funExt test))
    where
    test : (s : S₊ 2) → f (sym (fst σ s)) ≡ -ₖ f (fst σ s)
    test s = cong f (sym (Line.sign (fst σ) (snd σ) s))
      ∙ isoFunInjective (Iso-Kn-ΩKn+1 2) _ _
        (Line.sign (Kn→ΩKn+1 2 ∘ f ∘ fst σ) (cong (Kn→ΩKn+1 2) p ∙ Kn→ΩKn+10ₖ 2) s
          ∙ sym (Kn→ΩKn+1-ₖ 2 (f (fst σ s))))

private
  R : {n : ℕ} → coHom n L → coHom n L
  R {n} = coHomFun n sym

  abstract
    cancel : (n k : ℕ) {a : coHom n L} → Integral n a →
      (u v : coHom n L) → mul (suc k) u ≡ mul (suc k) v → u ≡ v
    cancel n k (e , _) u v p = isoFunInjective (fst e) u v
      (·lCancel d (fst read u) (fst read v)
        (ℤ·≡· d (fst read u) ∙ sym (homPresℤ· read u d)
        ∙ cong (fst read) p ∙ homPresℤ· read v d
        ∙ sym (ℤ·≡· d (fst read v))) (λ q → snotz (cong abs q)))
      where
      d : ℤ
      d = pos (suc k)
      read : GroupHom (coHomGr n L) ℤGroup
      read = GroupIso→GroupHom e

    flip : (n k : ℕ) (u : coHom n L) → -ₕ (mul k u) ≡ mul k (-ₕ u)
    flip n k u = sym (IsGroupHom.presinv (snd (multₗHom (coHomGroup n L) (pos k))) u)

    one : R D₁ ≡ -ₕ D₁
    one = Tr.rec (S.squash₂ _ _) (λ p → cong S.∣_∣₂ (funExt (reverses f p)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedKn 1)) (f (fst σ (pt (S₊∙ 2)))) (0ₖ 2)))
      where
      f : L → coHomK 2
      f = J.linear ∘ fst encode

    two : R D₂ ≡ D₂
    two = cancel 4 1 degree-four _ _ (sym (homPresℤ· (coHomMorph 4 sym) D₂ (pos 2))
      ∙ cong R (sym (square (fst encode))) ∙ cong₂ _⌣_ one one ∙ -ₕDistₗᵣ 2 2 D₁ D₁ ∙ square (fst encode))

    three : R D₃ ≡ -ₕ D₃
    three = cancel 6 2 degree-six _ _ (sym (homPresℤ· (coHomMorph 6 sym) D₃ (pos 3))
      ∙ cong R (sym (third (fst encode))) ∙ cong₂ _⌣_ one two ∙ sym (-ₕDistₗ 2 4 D₁ D₂)
      ∙ cong -ₕ_ (third (fst encode)) ∙ flip 6 3 D₃)

    four : R D₄ ≡ D₄
    four = cancel 8 3 eighth _ _ (sym (homPresℤ· (coHomMorph 8 sym) D₄ (pos 4))
      ∙ cong R (sym (fourth (fst encode))) ∙ cong₂ _⌣_ one three ∙ -ₕDistₗᵣ 2 6 D₁ D₃ ∙ fourth (fst encode))

D : L → coHomK 10
D = quintic ∘ fst encode

abstract
  five : S.∣ D ∘ sym ∣₂ ≡ S.∣ -ₖ_ ∘ D ∣₂
  five = cancel 10 4 tenth _ _ (sym (homPresℤ· (coHomMorph 10 sym) D₅ (pos 5))
    ∙ cong R (sym (fifth (fst encode))) ∙ cong₂ _⌣_ one four ∙ sym (-ₕDistₗ 2 8 D₁ D₄)
    ∙ cong -ₕ_ (fifth (fst encode)) ∙ flip 10 5 D₅)

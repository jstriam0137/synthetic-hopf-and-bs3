{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesCoefficients where

-- The two James–Hopf pullbacks and their products with the bottom
-- class give the four nontrivial columns through degree eleven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int using (pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; isSetℕ; snotz; module PlusBis)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistᵣ)
open import StemSeven.ProjectiveExtension using (L)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.WordCoordinates using (D₁; D₄; D₅; encode; eighth)
open import StemSeven.MiddleCoordinates using (D₂; D₃)
open import StemSeven.JamesPowers using (mul; right; left; square; third; fourth; fifth)
import StemSeven.NineRunClass as First
import StemSeven.RimRunClasses as Second
open import Cubical.Foundations.Pointed using (_→∙_)

-- Adapted from StemSeven.RimRunGenerator.RimRunArithmetic. Work over ℤ
-- before changing coefficients, since cancelling four uses torsion-freeness.
private
  H = coHomGr 8 L
  read = GroupIso→GroupHom (fst eighth)
  abstract
    reassociate : D₁ ⌣ (D₁ ⌣ D₂) ≡ (D₁ ⌣ D₁) ⌣ D₂
    reassociate = assoc-⌣ 2 2 4 D₁ D₁ D₂
      ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₂))
        (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 4)) refl) ∙ transportRefl _

    twelve : mul 2 (D₂ ⌣ D₂) ≡ mul 12 D₄
    twelve = sym (left 4 4 2 D₂ D₂) ∙ cong (_⌣ D₂) (sym (square (fst encode)))
      ∙ sym reassociate ∙ cong (D₁ ⌣_) (third (fst encode))
      ∙ right 2 6 3 D₁ D₃ ∙ cong (mul 3) (fourth (fst encode))
      ∙ sym (multiply H D₄ 3 4)

    cancel : (u v : fst H) → mul 4 u ≡ mul 4 v → u ≡ v
    cancel u v p = isoFunInjective (fst (fst eighth)) u v
      (·lCancel (pos 4) (fst read u) (fst read v)
        (ℤ·≡· (pos 4) (fst read u) ∙ sym (homPresℤ· read u (pos 4))
        ∙ cong (fst read) p ∙ homPresℤ· read v (pos 4)
        ∙ sym (ℤ·≡· (pos 4) (fst read v))) (λ q → snotz (cong abs q)))

-- These are definitionally JamesTest.James and JamesTest.Agreement.
module On (h : Second.U →∙ Second.V) (p : Second.Agreement h) where
  open Second.On h p public using (a; b)

  abstract
    four : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂)
    four = orient (First.On.calibrated h p)
      where
      orient : (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a) → (a ≡ D₂) ⊎ (a ≡ -ₕ D₂)
      orient (inl e) = inl (sym e)
      orient (inr e) = inr (sym (GroupTheory.invInv (coHomGr 4 L) a) ∙ cong -ₕ_ (sym e))

    six : (D₁ ⌣ a ≡ mul 3 D₃) ⊎ (D₁ ⌣ a ≡ -ₕ (mul 3 D₃))
    six = product four
      where
      product : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂) → (D₁ ⌣ a ≡ mul 3 D₃) ⊎ (D₁ ⌣ a ≡ -ₕ (mul 3 D₃))
      product (inl e) = inl (cong (D₁ ⌣_) e ∙ third (fst encode))
      product (inr e) = inr (cong (D₁ ⌣_) e ∙ sym (-ₕDistᵣ 2 4 D₁ D₂) ∙ cong -ₕ_ (third (fst encode)))

    eight : b ≡ mul 3 D₄
    eight = cancel b _ (multiply H b 2 2
      ∙ cong (mul 2) (cong (b +ₕ_) (rUnitₕ 8 b) ∙ sym (Second.On.relation h p))
      ∙ twelve ∙ multiply H D₄ 4 3)

    ten : D₁ ⌣ b ≡ mul 15 D₅
    ten = cong (D₁ ⌣_) eight ∙ right 2 8 3 D₁ D₄
      ∙ cong (mul 3) (fifth (fst encode)) ∙ sym (multiply (coHomGr 10 L) D₅ 3 5)

  module ModTwo (G : Group₀)
    (kill : (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)) where
    private
      module M = GroupStr (snd G)

      odd : (k : ℕ) (x : fst G) → pos (suc (k · 2)) ℤ[ G ]· x ≡ x
      odd zero x = M.·IdR x
      odd (suc k) x = cong (x M.·_) (cong (x M.·_) (odd k x)) ∙ kill-left x
        where
        kill-left : (y : fst G) → y M.· (y M.· y) ≡ y
        kill-left y = cong (y M.·_) (kill y) ∙ M.·IdR y

      signed : {A : Group₀} (f : GroupHom A G) {u v : fst A}
        → (u ≡ v) ⊎ (u ≡ GroupStr.inv (snd A) v) → fst f u ≡ fst f v
      signed f (inl e) = cong (fst f) e
      signed f {v = v} (inr e) = cong (fst f) e ∙ IsGroupHom.presinv (snd f) v
        ∙ sym (GroupTheory.invUniqueR G (kill (fst f v)))

    abstract
      four′ : (f : GroupHom (coHomGr 4 L) G) → fst f a ≡ fst f D₂
      four′ f = signed f four

      six′ : (f : GroupHom (coHomGr 6 L) G) → fst f (D₁ ⌣ a) ≡ fst f D₃
      six′ f = signed f six ∙ homPresℤ· f D₃ (pos 3) ∙ odd 1 _

      eight′ : (f : GroupHom (coHomGr 8 L) G) → fst f b ≡ fst f D₄
      eight′ f = cong (fst f) eight ∙ homPresℤ· f D₄ (pos 3) ∙ odd 1 _

      ten′ : (f : GroupHom (coHomGr 10 L) G) → fst f (D₁ ⌣ b) ≡ fst f D₅
      ten′ f = cong (fst f) ten ∙ homPresℤ· f D₅ (pos 15) ∙ odd 7 _

  -- Specialize to actual cohomology with arbitrary exponent-two
  -- coefficients, including the groups produced by FirstDetection.
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  import Cubical.Cohomology.EilenbergMacLane.Base as H
  import ChangeCoefficients as Change

  module Coefficients (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
    private
      module At (n : ℕ) = ModTwo (AbGroup→Group (H.coHomGr (suc n) A L))
        (Change.On.ModTwo.double A n two L)
      Coefficient : ℕ → Type₀
      Coefficient n = coHomK-ptd n →∙ EM∙ A n
      map : (n : ℕ) → Coefficient (suc n) →
        GroupHom (coHomGr (suc n) L) (AbGroup→Group (H.coHomGr (suc n) A L))
      map n f = Change.On.Map.induced A n f L

    abstract
      degree-four : (f : Coefficient 4) → fst (map 3 f) a ≡ fst (map 3 f) D₂
      degree-four f = At.four′ 3 (map 3 f)

      degree-six : (f : Coefficient 6) → fst (map 5 f) (D₁ ⌣ a) ≡ fst (map 5 f) D₃
      degree-six f = At.six′ 5 (map 5 f)

      degree-eight : (f : Coefficient 8) → fst (map 7 f) b ≡ fst (map 7 f) D₄
      degree-eight f = At.eight′ 7 (map 7 f)

      degree-ten : (f : Coefficient 10) → fst (map 9 f) (D₁ ⌣ b) ≡ fst (map 9 f) D₅
      degree-ten f = At.ten′ 9 (map 9 f)

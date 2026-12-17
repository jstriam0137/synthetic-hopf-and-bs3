{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ZetaTail where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _·_; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableSecond using (second-stem; second-stem-at-one)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Vanishing using (fourth-stem)
open import LowProducts using (η; ν; η·η)
open import SuspensionComposition using (iterate)
open import MuProduct using (module Right)
open import ElevenHighKernel
import TenthSuspensions as D
import TenthKernels as K
import TenthDetection as Tenth
import NullHopf as P
open ST using (∣_∣₂)
open IsGroupHom

-- If every possible kernel element is obtained from a cyclic
-- column, it suffices to kill the value on its generator.
module Column {A B : Group₀} (f : GroupHom A B)
  (k : ℕ) (chart : Cubical.Algebra.Group.Morphisms.GroupEquiv (ℤGroup/ suc k) A) where
  module X = Chart k A chart
  abstract
    zero : isInKer f X.generator → (x : fst A) → isInKer f x
    zero h x = cong (fst f) (sym (X.generates x)) ∙ homPresℤ· f X.generator i
      ∙ cong (i ℤ[ B ]·_) h ∙ rUnitℤ· B i
      where
      i : Cubical.Data.Int.Base.ℤ
      i = pos (fst (invEq (fst chart) x))

private
  module TenColumn = Column Tn.attaching 1 (second-stem 15)
  module ElevenColumn = Column El.attaching 1 (first 18)
  a = Right.by-η (S₊∙ 10) 17
  b = Right.by-η (S₊∙ 11) 18
  abstract
    ten-null : fst a P.s₁₀ ≡ 1π' 21
    ten-null = cong (fst a) P.at-ten ∙ cong ∣_∣₂ (∘∙-assoc (σ 1) (ν 12) (η 17))
      ∙ cong (fst (π'∘∙Hom 20 (σ 1))) (isContr→isProp (fourth-stem 11) ∣ ν 12 ∘∙ η 17 ∣₂ (1π' 21))
      ∙ pres1 (snd (π'∘∙Hom 20 (σ 1)))

    eleven-null : fst b P.s₁₁ ≡ 1π' 22
    eleven-null = cong (fst b) P.at-eleven ∙ cong ∣_∣₂ (∘∙-assoc (σ 2) (ν 13) (η 18))
      ∙ cong (fst (π'∘∙Hom 21 (σ 2))) (isContr→isProp (fourth-stem 12) ∣ ν 13 ∘∙ η 18 ∣₂ (1π' 22))
      ∙ pres1 (snd (π'∘∙Hom 21 (σ 2)))

-- The last two finite columns are the earlier Whitehead
-- generators followed by η. In both cases the ν η factor vanishes.
abstract
  ten-square : isInKer Tn.attaching TenColumn.X.generator
  ten-square = cong (fst Tn.attaching) (second-stem-at-one 15 ∙ sym (η·η 15))
    ∙ cong ∣_∣₂ (sym (∘∙-assoc Ten.W.w (η 16) (η 17)))
    ∙ cong (fst a) (sym K.mark-ten ∙ sym Tenth.Whitehead.ten)
    ∙ homPresℤ· a P.s₁₀ (pos 6) ∙ cong (pos 6 ℤ[ A₁₀ ]·_) ten-null ∙ rUnitℤ· A₁₀ _

  eleven-square : isInKer El.attaching ElevenColumn.X.generator
  eleven-square = cong (fst El.attaching) (first-at-one 18)
    ∙ cong (fst b) (sym Tenth.Whitehead.eleven)
    ∙ homPresℤ· b P.s₁₁ (pos 3) ∙ cong (pos 3 ℤ[ A₁₁ ]·_) eleven-null ∙ rUnitℤ· A₁₁ _

  ten-mono : isInjective E₁₀
  ten-mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ TenColumn.zero ten-square v })
    (Tn.preimage (7 , refl) (6 , refl) x p)

  eleven-mono : isInjective E₁₁
  eleven-mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ ElevenColumn.zero eleven-square v })
    (El.preimage (9 , refl) (8 , refl) x p)

  reflect : isInjective (iterate 20 9 3)
  reflect x p = ten-mono x (eleven-mono (fst E₁₀ x) (Last.descend (fst E₁₀ x) p))

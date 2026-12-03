{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualBarWordSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; GroupHom≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.DirectSumSelection as Free
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sums
import HopfInvariantOne.Algebra.TensorF2Bases as Tensor
import HopfInvariantOne.Algebra.TensorF2BasisComputation as Compute
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Read
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Graded

module Head (s : Bar.Slot) where
  module R = Read.One s using (module B; module A; module U; family; axis; admissible; represents)
  Index = BasisWord (suc (Bar.Slot.d s))
  chart = invGroupEquiv R.B.equivalence
  module F = Free.Construction Index (λ _ → Scalars)
  private
    at-degree : ∀ {n} (x y : R.family n) → Path R.U.C.Class (n , x) (n , y) → x ≡ y
    at-degree {n} x y p = sym (substRefl {B = R.family} x) ∙ cong (λ q → subst R.family q x) (isSetℕ n n refl (cong fst p)) ∙ fromPathP (congP (λ _ → snd) p)
  coordinate : ∀ i → chart .fst .fst (R.axis (R.admissible i)) ≡ F.basis i .fst true
  coordinate i = cong (chart .fst .fst) (at-degree _ _ (R.represents (R.admissible i) ∙ sym (R.B.on-word i)))
    ∙ retEq (R.B.equivalence .fst) (F.basis i .fst true)

Labels : L.List Bar.Slot → Type₀
Labels L.[] = Unit
Labels (s L.∷ ss) = Head.Index s × Labels ss
module FreeWords (ss : L.List Bar.Slot) = Free.Construction (Labels ss) (λ _ → Scalars)

chart : (ss : L.List Bar.Slot) → AbGroupEquiv (Bar.Bar ss) (FreeWords.Total ss)
chart L.[] = invGroupEquiv (Sums.Singleton.equivalence Scalars)
chart (s L.∷ ss) = Tensor.Construction.equivalence (Head.Index s) (Labels ss) (Bar.Slot.R.H s) (Bar.Bar ss) (Head.chart s) (chart ss)

words : ∀ ss → Labels ss → Read.Words ss
words L.[] tt = tt
words (s L.∷ ss) (a , b) = Read.One.admissible s a , words ss b
axis : ∀ ss → Labels ss → Bar.Bar ss .fst
axis ss z = Bar.pure ss (Read.input ss (words ss z))
computes : ∀ ss z → chart ss .fst .fst (axis ss z) ≡ FreeWords.basis ss z .fst true
computes L.[] tt = refl
computes (s L.∷ ss) (i , j) = Compute.Construction.on-pure (Head.Index s) (Labels ss) (Bar.Slot.R.H s) (Bar.Bar ss)
  (Head.chart s) (chart ss) (Read.One.axis s (Read.One.admissible s i)) (axis ss j) i j (Head.coordinate s i) (computes ss j)

module On (ss : L.List Bar.Slot) (G : AbGroup ℓ-zero) (f g : AbGroupHom (Bar.Bar ss) G) where
  separates : (∀ t → f .fst (axis ss t) ≡ g .fst (axis ss t)) → f ≡ g
  separates checked = GroupHom≡ (funExt λ x → cong (f .fst) (sym (retEq (chart ss .fst) x)) ∙ FreeWords.hom-agreement ss G l r agrees (chart ss .fst .fst x)
    ∙ cong (g .fst) (retEq (chart ss .fst) x))
    where
    undo : ∀ i → invEq (chart ss .fst) (FreeWords.basis ss i .fst true) ≡ axis ss i
    undo i = cong (invEq (chart ss .fst)) (sym (computes ss i)) ∙ retEq (chart ss .fst) (axis ss i)
    back = GroupEquiv→GroupHom (invGroupEquiv (chart ss))
    l = compGroupHom back f
    r = compGroupHom back g
    agrees : ∀ i b → l .fst (FreeWords.basis ss i .fst b) ≡ r .fst (FreeWords.basis ss i .fst b)
    agrees i true = cong (f .fst) (undo i) ∙ checked i ∙ sym (cong (g .fst) (undo i))
    agrees i false = IsGroupHom.pres1 (compGroupHom (FreeWords.basis ss i) l .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (FreeWords.basis ss i) r .snd))

module Total (range : Graded.Cutoffs) (n d : ℕ) where
  module T = Graded.In.At range n d using (Bar; lists; module Sum)
  module Into (G : AbGroup ℓ-zero) (f g : AbGroupHom T.Bar G) where
    separates : (∀ p i → f .fst (T.Sum.basis p .fst (axis (T.lists p) i)) ≡ g .fst (T.Sum.basis p .fst (axis (T.lists p) i))) → f ≡ g
    separates reads = GroupHom≡ (funExt (T.Sum.hom-agreement G f g (λ p x → cong (λ h → h .fst x)
      (On.separates (T.lists p) G (compGroupHom (T.Sum.basis p) f) (compGroupHom (T.Sum.basis p) g) (reads p)))))

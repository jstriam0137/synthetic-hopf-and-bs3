{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.GradedSphericalOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.EMHomotopySupport as EM
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.Geometry.StableOperationWordAction as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Basis
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear

module Tagged (X : Pointed₀) where
  H = λ (d : ℕ) → coHomRed d ℤ/2 X
  Total = Σ ℕ H
  square : ℕ → Total → Total
  square i (d , x) = d + i , SqRed⁺ d i x
  word : Words.Word → Total → Total
  word w (d , x) = Red.output d w , Red.At.reduced-word X d w x
  named : (d e : ℕ) (j : A.BasisWord e) (x : H d) →
    word (j .fst) (d , x) ≡ (d + e , Word.At.Data.word X d (j .fst) x e (j .snd .snd))
  named d e j x = ΣPathP (p , subst-filler H p (Red.At.reduced-word X d (j .fst) x))
    where p = Word.output-degree d (j .fst) ∙ cong (d +_) (j .snd .snd)
  at-degree : (d : ℕ) (u v : H d) → Path Total (d , u) (d , v) → u ≡ v
  at-degree d u v e = subst (λ q → PathP (λ i → H (q i)) u v)
    (isSetℕ d d (cong fst e) refl) (λ i → e i .snd)
  refl-map : (d : ℕ) (x : H d) → reduced-degree-map {A = X} refl x ≡ x
  refl-map d = ST.elim {B = λ x → reduced-degree-map {A = X} refl x ≡ x} (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (cong (_∘∙ f) (EM.Support.degree-map-refl ℤ/2 d) ∙ →∙Homogeneous≡ (isHomogeneousEM d) refl)
  regrade : {d t : ℕ} (p : d ≡ t) (x : H d) → Path Total (d , x) (t , reduced-degree-map p x)
  regrade {d} = J (λ t p → (x : H d) → Path Total (d , x) (t , reduced-degree-map p x)) λ x →
    cong (d ,_) (sym (refl-map d x))
  same-degree : (d : ℕ) {u v : H d} → u ≡ v → Path Total (d , u) (d , v)
  same-degree d = cong {A = H d} {B = λ _ → Total} (d ,_)
  after-regrading : {d t : ℕ} (p : d ≡ t) (u : H d) (v : H t) →
    v ≡ reduced-degree-map p u → Path Total (d , u) (t , v)
  after-regrading p u v eq = regrade p u ∙ same-degree _ (sym eq)

module Across (X Y : Pointed₀) (shift : ℕ → ℕ)
  (at : (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 X) (coHomRedGr (shift d) ℤ/2 Y)) where
  private
    module S = Tagged X
    module T = Tagged Y
  include : S.Total → T.Total
  include (d , x) = shift d , at d .fst x
  Squares = (i d : ℕ) (x : S.H d) → include (S.square i (d , x)) ≡ T.square i (include (d , x))
  module From (square : Squares) where
    commutes : (w : Words.Word) (d : ℕ) (x : S.H d) →
      include (S.word w (d , x)) ≡ T.word w (include (d , x))
    commutes [] d x = refl
    commutes (i ∷ w) d x = square i (Red.output d w) (Red.At.reduced-word X d w x)
      ∙ cong (T.square i) (commutes w d x)
    module In (k l e : ℕ) (stable : e < suc k) (higher : e < suc l)
      (x : S.H (suc k)) (y : T.H (suc l)) (input : include (suc k , x) ≡ (suc l , y))
      (deg : shift (suc k + e) ≡ suc l + e) where
      private
        n = suc k
        module I = Op.At k e stable using (module On; module Basis)
        module O = Op.At l e higher using (module On; module Basis)
        module B = Basis.At.Sum e using (basis; hom-agreement)
        module Tr = Bilinear.Transport Y using (hom)
        H = coHomRedGr (suc l + e) ℤ/2 Y
        target = at (n + e)
        lhs : AbGroupHom (Basis.At.Free e) H
        lhs = compGroupHom (I.On.evaluation X x) (compGroupHom target (Tr.hom _ _ deg))
        rhs : AbGroupHom (Basis.At.Free e) H
        rhs = O.On.evaluation Y y
        module Axis (j : A.BasisWord e) where
          u = Word.At.Data.word X n (j .fst) x e (j .snd .snd)
          v = Word.At.Data.word Y (suc l) (j .fst) y e (j .snd .snd)
          tagged : Path T.Total (shift (n + e) , target .fst u) (suc l + e , v)
          tagged = cong include (sym (S.named n e j x)) ∙ commutes (j .fst) n x
            ∙ cong (T.word (j .fst)) input ∙ T.named (suc l) e j y
          normal : subst T.H deg (target .fst u) ≡ v
          normal = T.at-degree (suc l + e) _ v
            (sym (ΣPathP {B = λ _ → T.H} (deg , subst-filler T.H deg (target .fst u))) ∙ tagged)
          on-word : lhs .fst (B.basis j .fst true) ≡ rhs .fst (B.basis j .fst true)
          on-word = cong (λ z → subst T.H deg (target .fst z)) (I.Basis.acts j X x) ∙ normal ∙ sym (O.Basis.acts j Y y)
        axis : (j : A.BasisWord e) (b : _) → lhs .fst (B.basis j .fst b) ≡ rhs .fst (B.basis j .fst b)
        axis j true = Axis.on-word j
        axis j false = IsGroupHom.pres1 (compGroupHom (B.basis j) lhs .snd)
          ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis j) rhs .snd))
      abstract
        natural : (θ : Basis.At.Free e .fst) →
          subst T.H deg (target .fst (Act.At.On.action k e stable θ X .fst x)) ≡
          Act.At.On.action l e higher θ Y .fst y
        natural = B.hom-agreement H lhs rhs axis

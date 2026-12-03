{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationWordAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as Word
import HopfInvariantOne.Algebra.AdemRewriting as Adem
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Linear
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Alg
import HopfInvariantOne.Geometry.RepresentedOperationCategory as Rep
import HopfInvariantOne.Geometry.StableReducedWordInclusion as W
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Red
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as Universal
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)

module Pull {X Y : Pointed₀} (f : X →∙ Y) where
  word : (n : ℕ) (w : Word.Word) (u : coHomRed n ℤ/2 Y) →
    coHomFun∙ (Red.output n w) f (Red.At.reduced-word Y n w u) ≡ Red.At.reduced-word X n w (coHomFun∙ n f u)
  word n [] u = refl
  word n (a ∷ w) u = SqRed⁺-natural (Red.output n w) a f _ ∙ cong (SqRed⁺ (Red.output n w) a) (word n w u)
  cast : {n m : ℕ} (p : n ≡ m) (v : coHomRed n ℤ/2 Y) →
    coHomFun∙ m f (subst (λ d → coHomRed d ℤ/2 Y) p v) ≡ subst (λ d → coHomRed d ℤ/2 X) p (coHomFun∙ n f v)
  cast {n} p v = J (λ m p → coHomFun∙ m f (subst (λ d → coHomRed d ℤ/2 Y) p v)
    ≡ subst (λ d → coHomRed d ℤ/2 X) p (coHomFun∙ n f v))
    (cong (coHomFun∙ n f) (substRefl v) ∙ sym (substRefl (coHomFun∙ n f v))) p

module At (k e : ℕ) (small : e < suc k) where
  n = suc k
  t = n + e
  K = EM∙ ℤ/2 n
  private
    module S = Stable.At k e small using (module S; reduced; reduced-word; word)
    module B = Linear.At.Sum e using (basis)
  module On (X : Pointed₀) (x : coHomRed n ℤ/2 X) where
    private
      module U = Universal.At.Test (typ X) n using (pull)
      module O = Act.Positive (k + e) X using (reduce)
      z = Act.Positive.forget k X x
    evaluation : AbGroupHom (Alg.Operations e) (coHomRedGr t ℤ/2 X)
    evaluation = compGroupHom (GroupEquiv→GroupHom S.S.equivalence)
      (compGroupHom (U.pull z t) (GroupEquiv→GroupHom O.reduce))
    computes : (b : Alg.Operations e .fst) → evaluation .fst b ≡ Act.At.On.action k e small b X .fst x
    computes b = refl
  module Basis (j : Adem.BasisWord e) where
    b = B.basis j .fst true
    private
      module Op = Act.At k e small b using (module On; natural)
      unit : coHomRed n ℤ/2 K
      unit = ST.∣ idfun∙ K ∣₂
      on-unit : Op.On.action K .fst unit ≡ S.word j
      on-unit = cong (Act.Positive.reduce (k + e) K .fst .fst)
        (Rep.right {n = n} {m = t} (S.S.equivalence .fst .fst b)) ∙ S.reduced-word j
      p = W.output-degree n (j .fst) ∙ cong (n +_) (j .snd .snd)
    abstract
      acts : (X : Pointed₀) (x : coHomRed n ℤ/2 X) →
        Op.On.action X .fst x ≡ W.At.Data.word X n (j .fst) x e (j .snd .snd)
      acts X = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong (Op.On.action X .fst) (cong ST.∣_∣₂ (sym (∘∙-idʳ f))) ∙ Op.natural f unit
        ∙ cong (coHomFun∙ t f) on-unit ∙ Pull.cast f p (Red.At.reduced-word K n (j .fst) unit)
        ∙ cong (subst (λ d → coHomRed d ℤ/2 X) p)
          (Pull.word f n (j .fst) unit ∙ cong (Red.At.reduced-word X n (j .fst)) (cong ST.∣_∣₂ (∘∙-idʳ f)))

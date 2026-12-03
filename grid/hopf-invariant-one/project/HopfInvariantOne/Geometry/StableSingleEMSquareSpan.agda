{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableSingleEMSquareSpan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_<_; splitℕ-≤; <-+-cancelˡ; suc-≤-suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.StableSquareExpressionTerms as T
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as S
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Serre.ConnectedLifting as CL

module At (Labels : Type₀) (degree : Labels → ℕ) (X : Pointed₀) where
  module Tm = T.At Labels degree X using (module E; H; module Read)
  module E = Tm.E
  module Generator (g : E.Generators Tm.H) (k : ℕ) (f : X →∙ EM∙ ℤ/2 (suc k))
    (s : E.Term (suc k)) (starts : E.evaluate Tm.H g s ≡ coHomFun∙ (suc k) f ST.∣ idfun∙ _ ∣₂) where
    n = suc k
    K = EM∙ ℤ/2 n
    u : coHomRed n ℤ/2 K
    u = ST.∣ idfun∙ K ∣₂
    module A = Tm.Read g using (Covered; add; word; eval; transport-eval; module Pull)
    module P = A.Pull f using (read; word-read; transport-read)
    module In (r : ℕ) (small : r < n) where
      module B = S.At k r small using (Source; reduced; reduced-word; Word; word; module S)
      private
        t = n + r
        hom : AbGroupHom B.Source (coHomRedGr t ℤ/2 X)
        hom = compGroupHom (GroupEquiv→GroupHom B.reduced) (coHomHom∙ t f)
        hit : (i : B.Word) → A.Covered (hom .fst (B.S.B.B.basis i .fst true))
        hit i = PT.∣ subst E.Term p (A.word (i .fst) s) , A.transport-eval p _
          ∙ cong (subst (λ d → coHomRed d ℤ/2 X) p) (P.word-read (i .fst) s u starts)
          ∙ P.transport-read p _ ∙ sym (cong (P.read t) (B.reduced-word i)) ∣₁
          where p = Red.output-degree n (i .fst) ∙ cong (n +_) (i .snd .snd)
        origin : A.Covered (hom .fst (AbGroupStr.0g (B.Source .snd)))
        origin = PT.∣ E.zero-term , sym (IsGroupHom.pres1 (hom .snd)) ∣₁
        on-basis : (i : B.Word) (a : _) → A.Covered (hom .fst (B.S.B.B.basis i .fst a))
        on-basis i false = subst (λ x → A.Covered (hom .fst x)) (sym (IsGroupHom.pres1 (B.S.B.B.basis i .snd))) origin
        on-basis i true = hit i
        induction : (x : B.Source .fst) → A.Covered (hom .fst x)
        induction = DS.DS-Ind-Prop.f _ _ _ _ (λ _ → PT.squash₁) origin on-basis
          (λ {x} {y} p q → subst A.Covered (sym (IsGroupHom.pres· (hom .snd) x y)) (A.add p q))
      abstract
        covers : (x : coHomRed t ℤ/2 K) → A.Covered (P.read t x)
        covers x = subst (λ z → A.Covered (P.read t z)) (secEq (B.reduced .fst) x) (induction (invEq (B.reduced .fst) x))
    private
      below : (d : ℕ) → d < n → (x : coHomRed d ℤ/2 K) → 0ₕ∙ d ≡ x
      below d less = ST.elim (λ _ → ST.isSetPathImplicit) (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
        (funExt (Iso.inv (CL.Sections.evaluation-iso K (suc d)
          (connected-type-≤ (2 + d) (suc n) (suc-≤-suc less) (isConnectedEM n))
          (λ x → pt (EM∙ ℤ/2 d) ≡ h .fst x) (λ _ → isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _)) (sym (h .snd))))))
    abstract
      covers : (d : ℕ) → d < n + n → (x : coHomRed d ℤ/2 K) → A.Covered (P.read d x)
      covers d range x with splitℕ-≤ n d
      ... | inl (r , eq) = subst (λ t → (y : coHomRed t ℤ/2 K) → A.Covered (P.read t y)) p
        (In.covers r (<-+-cancelˡ {k = n} (subst (_< n + n) (sym p) range))) x
        where
        p : n + r ≡ d
        p = +-comm n r ∙ eq
      ... | inr less = PT.∣ E.zero-term , sym (IsGroupHom.pres1 (coHomHom∙ d f .snd)) ∙ cong (P.read d) (below d less x) ∣₁

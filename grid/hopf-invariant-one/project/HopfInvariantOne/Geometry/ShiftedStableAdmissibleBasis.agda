{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedStableAdmissibleBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isProp×; isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+; +-comm; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤SumLeft; splitℕ-≤; <-+-cancelˡ; suc-≤-suc; <-irrefl; ≤-trans)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; trivGroupHom; idGroupHom; makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open import HopfInvariantOne.Geometry.StableReducedWordInclusion using (output-degree)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Serre.ConnectedLifting as CL

F₂ = CommRing→AbGroup BoolCR
Label : (a d : ℕ) → Type₀
Label a d = Σ[ w ∈ W.Word ] W.Admissible w × (a + W.degree w ≡ d)
module Words (a d : ℕ) = DS.Construction (Label a d) (λ _ → F₂)
module Shift (a d : ℕ) where
  K = EM∙ ℤ/2 a
  H = coHomRedGr d ℤ/2 K
  u : coHomRed a ℤ/2 K
  u = ST.∣ idfun∙ K ∣₂
  word : Label a d → H .fst
  word (w , adm , deg) = subst (λ t → coHomRed t ℤ/2 K) (output-degree a w ∙ deg) (Reduced.At.reduced-word K a w u)
  Chart = Σ[ e ∈ AbGroupEquiv (Words.Total a d) H ] ((w : Label a d) → e .fst .fst (Words.basis a d w .fst true) ≡ word w)

module Positive (k : ℕ) where
  a = suc k
  K = EM∙ ℤ/2 a
  module Offset (r : ℕ) (small : r < a) where
    private
      d = a + r
      module B = Stable.At k r small using (reduced; reduced-word)
      to : Label a d → A.BasisWord r
      to (w , h , p) = w , h , inj-m+ {m = a} p
      from : A.BasisWord r → Label a d
      from (w , h , p) = w , h , cong (a +_) p
      e : Label a d ≃ A.BasisWord r
      e = isoToEquiv (iso to from (λ b → Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) refl)
        (λ b → Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) refl))
      module R = Reindex.Reindex (Label a d) (A.BasisWord r) e F₂ using (equivalence)
    abstract
      chart : Shift.Chart a d
      chart .fst = compGroupEquiv R.equivalence B.reduced
      chart .snd (w , h , p) = B.reduced-word (to (w , h , p))
        ∙ cong (λ q → subst (λ t → coHomRed t ℤ/2 K) q (Reduced.At.reduced-word K a w (Shift.u a d)))
          (isSetℕ _ _ _ _)
  module Below (d : ℕ) (less : d < a) where
    private
      module Wd = Words a d using (Total; hom-agreement)
      H = Shift.H a d
      impossible : Label a d → Empty.⊥
      impossible (w , h , p) = <-irrefl (≤-trans less (subst (λ t → a Cubical.Data.Nat.Order.≤ t) p (≤SumLeft {n = a} {k = W.degree w})))
      domain-contr : isContr (Wd.Total .fst)
      domain-contr = AbGroupStr.0g (Wd.Total .snd) , Wd.hom-agreement Wd.Total trivGroupHom idGroupHom (λ i → Empty.rec (impossible i))
      codomain-contr : isContr (H .fst)
      codomain-contr = 0ₕ∙ d , ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM d) (funExt (Iso.inv (CL.Sections.evaluation-iso K (suc d)
          (connected-type-≤ (2 + d) (suc a) (suc-≤-suc less) (isConnectedEM a))
          (λ x → pt (EM∙ ℤ/2 d) ≡ f .fst x) (λ _ → isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _)) (sym (f .snd))))))
    abstract
      chart : Shift.Chart a d
      chart .fst .fst = isContr→Equiv domain-contr codomain-contr
      chart .fst .snd = makeIsGroupHom λ _ _ → isContr→isProp codomain-contr _ _
      chart .snd i = Empty.rec (impossible i)
  abstract
    chart : (d : ℕ) → d < a + a → Shift.Chart a d
    chart d stable with splitℕ-≤ a d
    ... | inl (r , eq) = subst (Shift.Chart a) p (Offset.chart r (<-+-cancelˡ {k = a} (subst (_< a + a) (sym p) stable)))
      where
      p : a + r ≡ d
      p = +-comm a r ∙ eq
    ... | inr less = Below.chart d less

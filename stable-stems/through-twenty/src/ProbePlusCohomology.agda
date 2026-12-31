{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbePlusCohomology where

-- The obstruction is a genuine new relation. Below it, the old
-- character and every lower comparison pass to the new fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeNextBockstein where
  -- Reduce the Bockstein of an arbitrary degree-63 class.
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import SteenrodOnClasses using (first-word)
  import SphereReductionDomain
  import IntegralFirstSquare
  open ST using (∣_∣₂)

  module I = SphereReductionDomain.At 63 using (s)
  module E = IntegralFirstSquare.Degree 61 using (reads; β)

  private
    module A = At (K 63)
    ι : fst (H (K 63) 63)
    ι = ∣ idfun∙ (K 63) ∣₂

    abstract
      reads : ∣ I.s ∘∙ E.β ∣₂ ≡ SqRed⁺ 63 1 ι
      reads = E.reads ∙ A.R.faithful 64 _ _
        (first-word {X = K 63} {n = 63} ι ∙ sym (A.R.square 63 1 ι))

  module On (G : Pointed₀) where
    abstract
      pull : (f : G →∙ K 63) → ∣ I.s ∘∙ (E.β ∘∙ f) ∣₂ ≡ SqRed⁺ 63 1 ∣ f ∣₂
      pull f = cong ∣_∣₂ (sym (∘∙-assoc I.s E.β f)) ∙ cong (coHomFun∙ 64 f) reads
        ∙ SqRed⁺-natural 63 1 f ι ∙ cong (SqRed⁺ 63 1) (cong ∣_∣₂ (∘∙-idʳ f))

private module ProbeNinthLive where
  -- The old five relations do not hit Sq⁴ Sq⁹ v. Its (11,2)
  -- coefficient survives, since every old v term ends in Sq¹.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool using (Bool; true; false)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open IsGroupHom

  open import Cubical.Data.Bool using (true≢false)
  import Cubical.Data.Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import TowerProbeEquations using (target; module I; module C)
  open import TowerProbe using (G; iv; v)
  open import TowerProbeFibres using (j; p)
  open import TowerProbeFibreReadings using (injective64)
  open import ProbeAxesValues using (u₅₁)
  open import ProbeHighRestriction using (iᵥ)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  open import BinarySubspace using (Subspace; kernelOf)
  open import ProbeFifthShift using (ninth)
  import ProbeFifthShift
  import ProbeMatrix
  import ProbeHighRestriction
  import ProbeTargetSpan
  import SingleEMBasis

  weight : Word → Bool
  weight (11 ∷ 2 ∷ []) = true
  weight _ = false

  module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open ProbeFifthShift.On c e using (U; to-G; Q; matches)
    module P = ProbeHighRestriction.Over c e using (f; equations; p₀; module A)
    private
      module V = ProbeMatrix.V64 c e (SingleEMBasis.Window.extend 50 13 (37 , refl)) weight
        using (module X; on63; on72; on9; ong; ont; row)
      module N = Functor ℤ/2 64 using (compose; homotopy)
      module A = At (K 51)
      module M = P.A.Range 64 (17 , refl) using (from-target)
      z = SqRed⁺ 60 4 ninth

      ker : Subspace (H target 64)
      ker = kernelOf {V = Scalars} V.row

      abstract
        sees : fst V.X.χ (coHomFun∙ 64 iv z) ≡ true
        sees = cong (fst V.X.χ) (SqRed⁺-natural 60 4 iv ninth
          ∙ cong (SqRed⁺ 60 4) (SqRed⁺-natural 51 9 iv ∣ v ∣₂
            ∙ cong (SqRed⁺ 51 9) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))))
          ∙ V.X.reads 10 (4 ∷ 9 ∷ []) (SqRed⁺ 60 4 (SqRed⁺ 51 9 u₅₁))
            (A.R.word-agrees 51 (4 ∷ 9 ∷ []) u₅₁) tt

        off : (x : fst (H target 64)) → fst V.row x ≡ false
        off = ProbeTargetSpan.span64 ker V.on63 V.on72 V.on9 V.ong V.ont

        misses : (x : fst (H target 64)) → ¬ coHomFun∙ 64 P.f x ≡ coHomFun∙ 64 p z
        misses x t = true≢false (sym sees ∙ cong (fst V.X.χ) (sym equal) ∙ off x)
          where
          equal : coHomFun∙ 64 (P.equations ∘∙ iv) x ≡ coHomFun∙ 64 iv z
          equal = isInjective→isMono (coHomHom∙ 64 j) injective64
            (N.compose j (P.equations ∘∙ iv) x
             ∙ N.homotopy ((P.equations ∘∙ iv) ∘∙ j) (P.f ∘∙ iᵥ) (λ _ → refl) x
             ∙ sym (N.compose iᵥ P.f x) ∙ cong (coHomFun∙ 64 iᵥ) t
             ∙ N.compose iᵥ p z ∙ N.homotopy (p ∘∙ iᵥ) (iv ∘∙ j) (λ _ → refl) z
             ∙ sym (N.compose j iv z))

    abstract
      nonzero : ¬ SqRed⁺ 63 1 ∣ Q ∣₂ ≡ 0ₕ∙ 64
      nonzero h = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , t) → misses v t })
        (M.from-target (coHomFun∙ 64 p z) (N.compose P.p₀ p z ∙ SqRed⁺-natural 60 4 to-G ninth
          ∙ sym (matches true) ∙ h))

private module ProbePlusRange where
  -- For a degree-64 integral relation that survives after reduction,
  -- restriction to its fibre is an isomorphism through degree 63.
  -- The kernel in degree 64 is precisely the binary line it spans.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool using (Bool; true; false)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open IsGroupHom

  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  import Cubical.HITs.Truncation as Tr
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  import StableFiberPullback
  import SphereReductionDomain
  import IntegralCoordinateKernel
  module Out = SphereReductionDomain.At 63 using (Z; s)

  private
    abstract
      gap : (k : ℕ) → k ≤ 63 → isProp (fst (H Out.Z k))
      gap k (m , p) x y = clear x ∙ sym (clear y)
        where
        c : isConnected (2 + k) (typ Out.Z)
        c = isConnectedSubtr (2 + k) m
          (subst (λ d → isConnected d (typ Out.Z))
            (cong suc (sym (Cubical.Data.Nat.+-suc m k)) ∙ sym (Cubical.Data.Nat.+-suc m (suc k)))
            (subst (λ d → isConnected (2 + d) (typ Out.Z)) (sym p) (isConnectedKn 63)))
        clear : (z : fst (H Out.Z k)) → z ≡ 0ₕ∙ k
        clear = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM k) (funExt λ y →
            cong (Tr.rec (hLevelEM ℤ/2 k) (fst u))
              (isContr→isProp c Tr.∣ y ∣ₕ Tr.∣ pt Out.Z ∣ₕ) ∙ snd u))

      cases : (x : fst (H Out.Z 64)) → T.∥ (x ≡ 0ₕ∙ 64) ⊎ (x ≡ ∣ Out.s ∣₂) ∥₁
      cases = ST.elim (λ _ → isProp→isSet T.squash₁)
        (λ f → T.∣ IntegralCoordinateKernel.At.two 63 f ∣₁)

  module On {U : Pointed₀} (c : isConnected 42 (typ U)) (f : U →∙ Out.Z)
      (live : ¬ ∣ Out.s ∘∙ f ∣₂ ≡ 0ₕ∙ 64) where
    module A = StableFiberPullback.At 40 f c (isConnectedSubtr 43 22 (isConnectedKn 63)) ℤ/2
      using (module Range; F; connected; p)
    open A public using (F; p; connected)
    module H₆₄ = A.Range 64 (17 , refl) using (from-target)
    module H₆₃ = A.Range 63 (18 , refl) using (mono; onto)
    private
      abstract
        mono : isInjective (coHomHom∙ {G = ℤ/2} 64 f)
        mono x e = T.rec (ST.squash₂ _ _) (λ where
          (inl z) → z
          (inr z) → Empty.rec (live (cong (coHomFun∙ 64 f) (sym z) ∙ e))) (cases x)

    abstract
      low : (k : ℕ) → k ≤ 62 → isSurjective (coHomHom∙ {G = ℤ/2} k p)
      low k h = A.Range.low k (Cubical.Data.Nat.Order.≤-trans
        (Cubical.Data.Nat.Order.suc-≤-suc h) (19 , refl)) (gap (suc k) (Cubical.Data.Nat.Order.suc-≤-suc h))

      onto : isSurjective (coHomHom∙ {G = ℤ/2} 63 p)
      onto = H₆₃.onto mono

      injective : isInjective (coHomHom∙ {G = ℤ/2} 63 p)
      injective = H₆₃.mono (gap 63 (0 , refl))

      kernel : (x : fst (H U 64)) → coHomFun∙ 64 p x ≡ 0ₕ∙ 64 →
        T.∥ (x ≡ 0ₕ∙ 64) ⊎ (x ≡ ∣ Out.s ∘∙ f ∣₂) ∥₁
      kernel x h = T.rec T.squash₁ (λ { (v , t) → T.map (λ where
        (inl z) → inl (sym t ∙ cong (coHomFun∙ 64 f) z ∙ pres1 (snd (coHomHom∙ 64 f)))
        (inr z) → inr (sym t ∙ cong (coHomFun∙ 64 f) z)) (cases v) }) (H₆₄.from-target x h)

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
open IsGroupHom

open import TowerProbe using (G)
open import TowerProbeEquations using (module C; module I)
open import Cubical.Relation.Nullary using (¬_)
open import ProbePlus using (module Out)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SteenrodCoefficient using (module B)
import ProbeHighRestriction

import ProbeMeasurement
import SurjectiveHomFactor

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlus.On c e public
  module M = ProbeMeasurement.On c e using (character; marked; bockstein; pull59)
  abstract
    readsβ : ∣ Out.s ∘∙ βQ ∣₂ ≡ SqRed⁺ 63 1 ∣ Q ∣₂
    readsβ = ProbeNextBockstein.On.pull U Q

    live : ¬ ∣ Out.s ∘∙ βQ ∣₂ ≡ 0ₕ∙ 64
    live z = ProbeNinthLive.On.nonzero c e (sym readsβ ∙ z)

  open ProbePlusRange.On (ProbeHighRestriction.Over.A.connected c e) βQ live
    public using (connected; onto; injective; kernel; low)
  private
    abstract
      vanishes : (z : fst (H U 63)) → coHomFun∙ 63 d z ≡ 0ₕ∙ 63 → fst M.character z ≡ false
      vanishes z h = cong (fst M.character) (injective z h) ∙ pres1 (snd M.character)
    module D = SurjectiveHomFactor.Along (coHomHom∙ 63 d) M.character onto vanishes
      using (agrees; factor)

  character : AbGroupHom (H U⁺ 63) Scalars
  character = D.factor
  abstract
    agrees : (z : fst (H U 63)) → fst character (coHomFun∙ 63 d z) ≡ fst M.character z
    agrees = D.agrees

    reads-G : (z : fst (H G 63)) → fst character (coHomFun∙ 63 project z) ≡ fst M.character (coHomFun∙ 63 to-G z)
    reads-G z = cong (fst character) (sym (Functor.compose ℤ/2 63 d to-G z))
      ∙ agrees (coHomFun∙ 63 to-G z)

    marked : fst character (coHomFun∙ 63 project C.a) ≡ true
    marked = reads-G C.a ∙ M.marked

    bockstein : (z : fst (H U⁺ 62)) → fst character (SqRed⁺ 62 1 z) ≡ false
    bockstein z = T.rec (B.is-set _ _) (λ { (x , q) →
      cong (fst character) (cong (SqRed⁺ 62 1) (sym q) ∙ sym (SqRed⁺-natural 62 1 d x))
        ∙ agrees (SqRed⁺ 62 1 x) ∙ M.bockstein x }) (low 62 (0 , refl) z)

    pull59 : (x : fst (H U⁺ 59)) → T.∥ Σ[ y ∈ fst (H G 59) ] coHomFun∙ 59 project y ≡ x ∥₁
    pull59 x = T.rec T.squash₁ (λ { (z , p) → T.map (λ { (y , q) → y ,
        sym (Functor.compose ℤ/2 59 d to-G y) ∙ cong (coHomFun∙ 59 d) q ∙ p }) (M.pull59 z) })
      (low 59 (3 , refl) x)

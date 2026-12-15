{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemEight where

-- The marked eighth-stem subgroup. The order of the axes is ν̄, ση.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; _≃_; isEquiv; isPropIsEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sum.Properties using (isProp⊎)
open import Cubical.HITs.Susp using (merid)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import StableStems.Range using (module Stem)
open import StableStems.Third using (third-stem; third-stem-at-one)
import StableStems.ClassicalLow as Low
import StemSeven.Cyclic120 as Cyclic
import ConeMarked as M
import ConeTestEta as Test
import EtaSigma
import StableProducts
import NuBar
import SphereSections
open import EighthStem public using (ν̄; ση; ν̄-nonzero; ση-nonzero; twice-ν̄; twice-ση;
  hom; first; second; i₊; module Cone)
open EighthStem.Involutions public using (Klein; e₁; e₂)
open import SuspendedClasses using (up∙; pointed)
import ConeRepresentatives as R
import StableComparison

private
  module T = NuBar.T
  open R using (η₆; ν₈; i; e₄; e₇)
  G = Stem.G 8 0
  H = π'Gr 17 M.Cη₁₀
  j = PointedArrow.quotient M.η₁₀

  abstract
    bottom-cell : ∣ e₄ ∘∙ up∙ 4 i ∣₂ ≡ ∣ j ∣₂
    bottom-cell = pointed (isConnectedSubtr 3 8 con) (e₄ ∘∙ up∙ 4 i) j
      (funExt (R.C.bottom 4))
      where
      con : isConnected 11 (typ M.Cη₁₀)
      con = isConnectedCofib 9 (isConnectedFunCancel' (fst M.η₁₀) (λ _ → tt) 10
        (isConnected→isConnectedFun 11 (sphereConnected 10))
        (isConnected→isConnectedFun 10 (isConnectedSubtr 10 2 (sphereConnected 11))))

    marked : fst (fst (third-stem 12)) (1 , tt) ≡ ∣ up∙ 9 ν₈ ∣₂
    marked = third-stem-at-one 12 ∙ cong ∣_∣₂ (sym R.ν₁₇-agrees)

    two-η : pos 2 ℤ[ π'Gr 19 (S₊∙ 19) ]· ∣ up∙ 13 η₆ ∣₂ ≡ 1π' 20
    two-η = Cyclic.Chart.period 1 (Stem.G 1 16) (Low.first 16) ∣ up∙ 13 η₆ ∣₂

  module At (v : S₊∙ 11 →∙ R.B) (p : R.q ∘∙ v ≡ ν₈) (r : T.Left) where
    module A = R.At v p
    f = T.extension r ∘∙ e₇
    module D = StableComparison.On η₆ ν₈ v f (R.C.equiv 4)
    x = ∣ (e₄ ∘∙ up∙ 4 v) ∘∙ up∙ 7 ν₈ ∣₂
    y = ∣ (e₄ ∘∙ up∙ 4 i) ∘∙ (f ∘∙ up∙ 7 v) ∣₂

    abstract
      bottom : ∣ f ∘∙ up∙ 7 i ∣₂ ≡ ∣ up∙ 2 ν₈ ∣₂
      bottom = pointed (isConnectedSubtr 3 8 (sphereConnected 10))
        (f ∘∙ up∙ 7 i) NuBar.ν₁₀ (funExt λ a →
          cong (fst (T.extension r)) (R.C.bottom 7 a) ∙ T.restrict r a)
        ∙ cong ∣_∣₂ (sym R.ν₁₀-agrees)

      right : x ≡ Cone.Vν
      right = cong ∣_∣₂ (cong ((e₄ ∘∙ up∙ 4 v) ∘∙_) R.ν₁₅-agrees)
        ∙ cong (ST.map (_∘∙ M.ν₁₅)) A.low

      left : y ≡ fst i₊ ν̄
      left = cong (ST.map (_∘∙ (f ∘∙ up∙ 7 v))) bottom-cell
        ∙ cong (fst i₊) (cong ∣_∣₂ (∘∙-assoc (T.extension r) e₇ (up∙ 7 v)) ∙ A.bracket r)

      identify : fst i₊ ν̄ ≡ Cone.double
      identify = sym left ∙ D.formula p bottom (third-stem 12) marked two-η
        (cong (pos 4 ℤ[ H ]·_) right ∙ EighthStem.four-Vν) ∙ cong (pos 2 ℤ[ H ]·_) right

abstract
  comparison : fst i₊ ν̄ ≡ Cone.double
  comparison = PT.rec2 (ST.squash₂ _ _) (λ { (v , p) (r , _) → At.identify v p r })
    R.lifts NuBar.B.choices

  survives : ¬ (fst i₊ ν̄ ≡ 1π' 18)
  survives z = Cone.double-nonzero (sym comparison ∙ z)

  injective : isMono hom
  injective = EighthStem.sufficient survives

  independent : ¬ (ν̄ ≡ ση)
  independent = fst EighthStem.criterion injective

  detected : ¬ Test.Null ν̄
  detected = fst EighthStem.separation injective

  no-extension : (s : T.Right) → ¬ EighthStem.Cells.At.Extends s
  no-extension s e = detected (invEq (EighthStem.Cells.At.extension-test s) e)

-- An explicit subgroup at every stable sphere and every section that
-- sees stem eight. The second vector at cutoff eight is the product.
module Along {K : Group₀} (e : GroupEquiv G K) where
  inclusion : GroupHom Klein K
  inclusion = compGroupHom hom (GroupEquiv→GroupHom e)

  abstract
    mono : isMono inclusion
    mono {a} {b} p = injective {a} {b} (sym (retEq (fst e) (fst hom a))
      ∙ cong (invEq (fst e)) p ∙ retEq (fst e) (fst hom b))

    on-first : fst inclusion e₁ ≡ fst (fst e) ν̄
    on-first = cong (fst (fst e)) first

    on-second : fst inclusion e₂ ≡ fst (fst e) ση
    on-second = cong (fst (fst e)) second

module Sphere (k : ℕ) = Along (Stem.stabilize 8 k)
module Spectrum (k : ℕ) = Along (SphereSections.from-base 8 k)

module Product where
  open StableProducts.Eight using (product; σ; η)
  on-second : fst (Spectrum.inclusion 0) e₂ ≡ product σ η
  on-second = Spectrum.on-second 0 ∙ sym StableProducts.Eight.marked

-- If y generates the kernel and x maps to z, the fiber over z consists
-- of x and xy. This also expresses surjectivity of the pair in terms of
-- the next kernel in the exact sequence.
module ExactPair {U W K : Group₀} (a : GroupHom U W) (b : GroupHom W K) where
  private
    module A = GroupStr (snd U)
    module B = GroupStr (snd W)
    module C = GroupStr (snd K)
    open IsGroupHom

  module Marked (x y : fst U) (z : fst W)
    (nx : ¬ (x ≡ A.1g)) (ny : ¬ (y ≡ A.1g)) (nz : ¬ (z ≡ B.1g))
    (xx : pos 2 ℤ[ U ]· x ≡ A.1g) (yy : pos 2 ℤ[ U ]· y ≡ A.1g)
    (commute : x A.· y ≡ y A.· x)
    (mark : fst a x ≡ z) (kill : fst a y ≡ B.1g)
    (ker : (t : fst U) → fst a t ≡ B.1g → (t ≡ A.1g) ⊎ (t ≡ y))
    (composite : (t : fst U) → fst b (fst a t) ≡ C.1g)
    (exact : (w : fst W) → fst b w ≡ C.1g → PT.∥ Σ[ t ∈ fst U ] fst a t ≡ w ∥₁) where

    private
      module P = EighthStem.Involutions.Pair U x y nx ny xx yy commute

    sum : fst U
    sum = x A.· y

    abstract
      sum-image : fst a sum ≡ z
      sum-image = pres· (snd a) x y ∙ cong₂ B._·_ mark kill ∙ B.·IdR _

      lifts : (t : fst U) → (fst a t ≡ z) ≃ ((t ≡ x) ⊎ (t ≡ sum))
      lifts t = propBiimpl→Equiv (B.is-set _ _) disjoint forward back
        where
        restore : (φ : fst U) → x A.· (A.inv x A.· φ) ≡ φ
        restore φ = A.·Assoc _ _ _ ∙ cong (A._· φ) (A.·InvR x) ∙ A.·IdL φ

        disjoint : isProp ((t ≡ x) ⊎ (t ≡ sum))
        disjoint = isProp⊎ (A.is-set _ _) (A.is-set _ _)
          (λ φ ψ → ny (sym (A.·IdL y) ∙ cong (A._· y) (sym (A.·InvL x))
            ∙ sym (A.·Assoc _ _ _) ∙ cong (A.inv x A.·_) (sym ψ ∙ φ) ∙ A.·InvL x))

        kernel : fst a t ≡ z → fst a (A.inv x A.· t) ≡ B.1g
        kernel p = pres· (snd a) _ _ ∙ cong₂ B._·_ (presinv (snd a) x) (p ∙ sym mark)
          ∙ B.·InvL _

        forward : fst a t ≡ z → (t ≡ x) ⊎ (t ≡ sum)
        forward p with ker (A.inv x A.· t) (kernel p)
        ... | inl φ = inl (sym (restore t) ∙ cong (x A.·_) φ ∙ A.·IdR _)
        ... | inr ψ = inr (sym (restore t) ∙ cong (x A.·_) ψ)

        back : (t ≡ x) ⊎ (t ≡ sum) → fst a t ≡ z
        back (inl φ) = cong (fst a) φ ∙ mark
        back (inr ψ) = cong (fst a) ψ ∙ sum-image

    -- An exact upper-bound problem on the two-cell complex. This section
    -- makes no assumption that the remaining kernel has been calculated.
    module UpperBound where
      Cases : fst W → Type₀
      Cases w = (w ≡ B.1g) ⊎ (w ≡ z)

      Bound : Type₀
      Bound = (w : fst W) → fst b w ≡ C.1g → Cases w

      private
        disjoint : (w : fst W) → isProp (Cases w)
        disjoint w = isProp⊎ (B.is-set _ _) (B.is-set _ _)
          (λ φ ψ → nz (sym ψ ∙ φ))

        locate : (t : fst U) → Cases (fst a t) → Σ[ φ ∈ fst Klein ] fst P.hom φ ≡ t
        locate t (inl p) with ker t p
        ... | inl φ = GroupStr.1g (snd Klein) , pres1 (snd P.hom) ∙ sym φ
        ... | inr ψ = e₂ , P.second ∙ sym ψ
        locate t (inr p) with fst (lifts t) p
        ... | inl φ = e₁ , P.first ∙ sym φ
        ... | inr ψ = ((1 , tt) , (1 , tt)) , sym ψ

        on-pair : (φ : fst Klein) → Cases (fst a (fst P.hom φ))
        on-pair ((zero , _) , (zero , _)) = inl (cong (fst a) (pres1 (snd P.hom)) ∙ pres1 (snd a))
        on-pair ((zero , _) , (suc _ , _)) = inl (cong (fst a) P.second ∙ kill)
        on-pair ((suc _ , _) , (zero , _)) = inr (cong (fst a) P.first ∙ mark)
        on-pair ((suc _ , _) , (suc _ , _)) = inr sum-image

      abstract
        complete : Bound → isEquiv (fst P.hom)
        complete bound = isoToIsEquiv (iso (fst P.hom) (λ t → fst (find t)) (λ t → snd (find t))
          (λ φ → mono {fst (find (fst P.hom φ))} {φ} (snd (find (fst P.hom φ)))))
          where
          mono : isMono P.hom
          mono = P.injective (λ h → nz (sym mark ∙ cong (fst a) h ∙ kill))
          find : (t : fst U) → Σ[ φ ∈ fst Klein ] fst P.hom φ ≡ t
          find t = locate t (bound _ (composite t))

        necessary : isEquiv (fst P.hom) → Bound
        necessary e w p = PT.rec (disjoint w) (λ { (t , h) →
          subst Cases (cong (fst a) (secEq chart t) ∙ h) (on-pair (invEq chart t)) })
          (exact w p)
          where
          chart : fst Klein ≃ fst U
          chart = fst P.hom , e

      criterion : isEquiv (fst P.hom) ≃ Bound
      criterion = propBiimpl→Equiv (isPropIsEquiv _) (isPropΠ λ w → isPropΠ λ _ → disjoint w)
        necessary complete

      chart : Bound → GroupEquiv Klein U
      chart ψ = (fst P.hom , complete ψ) , snd P.hom

q₊ = π'∘∙Hom 17 M.q

private
  abstract
    composite : (x : fst G) → fst q₊ (fst i₊ x) ≡ 1π' 18
    composite = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      pointed (isConnectedSubtr 3 10 (sphereConnected 12)) (M.q ∘∙ (j ∘∙ f))
        (const∙ _ _) (funExt λ _ → sym (merid (pt (S₊∙ 11))))

module LiftClasses = ExactPair.Marked i₊ q₊ ν̄ ση Cone.double ν̄-nonzero ση-nonzero Cone.double-nonzero
  twice-ν̄ twice-ση (EighthStem.Involutions.commute₈ ν̄ ση) comparison EtaSigma.killed
  (λ t p → Test.null→cases t (fst (EighthStem.same-kernel t) p))
  composite (Test.Covariant.On.image M.η₁₀)

open LiftClasses public using (sum; sum-image; lifts; module UpperBound)

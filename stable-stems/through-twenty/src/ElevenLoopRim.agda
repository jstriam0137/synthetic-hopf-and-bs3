{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenLoopRim where

-- The first looped James attachment on S¹¹. Its rim is spherical
-- through degree 29. We use its generator and the right product by η
-- in the next degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import SuspendedEtaChain using (η₃)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import LoopExtension using (module Geometry; module DegreeRestriction; module R; adjoint)
open import TwelfthLoopDescent using (Source; inclusion)
open import SevenFibreHopf using (module Adj)
import LoopRimObstruction
import LoopCorrection
import CriticalEleven
import EtaAdjointBoundary
import StemSeven.EtaPre as Pre
import AdditiveAdjunction
open ST using (∣_∣₂)
open IsGroupHom

open Geometry using (module B; f; F; cover; cover-connected; projection; projects)
G = Ω B.stage
read = Ω→ B.read
Y = Tr.hLevelTrunc∙ 25 (Ω (S₊∙ 12))
unit : Ω (S₊∙ 12) →∙ Y
unit = Tr.∣_∣ₕ , refl
r = Ω→ unit ∘∙ read
η = Stem.suspend 1 η₃
D = π'Gr 19 F
u = ∣ cover ∣₂
c = π'-comm 18 {A = F}
p = π'∘∙Hom 19 projection
pη = π'∘∙Hom 20 projection
e = π'∘∙Hom 20 r
module A = Adj (S₊∙ 10)
private module I = DegreeRestriction.Infinite
module E = Pre.With (η 17)
module J = Pre.With (η 16)

abstract
  connected : isConnected 3 (typ F)
  connected = isConnectedSubtr 3 18 (Geometry.connected (pt G))

  high : isConnectedFun 24 (fst read)
  high = isConnectedFunSubtr 24 8 _ (isConnectedΩ^→ 32 1 B.read B.read-connected)

  triangle : read ∘∙ f ≡ inclusion
  triangle = sym (Ω→∘∙ B.read B.bottom) ∙ cong Ω→ Geometry.agree

  level : isOfHLevel 24 (typ (Ω Y))
  level = isOfHLevelPath' 24 (Tr.isOfHLevelTrunc 25) _ _

  comparison : isConnectedFun 24 (fst r)
  comparison = isConnectedComp _ _ 24 (isConnectedΩ^→ 24 1 unit
    (elim.isConnectedPrecompose (fst unit) 25
      (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl))) high

  equivalence : isEquiv (fst e)
  equivalence = snd (fst (BijectionIsoToGroupEquiv (bijIso e
    (post-injective 20 r (isConnectedFunSubtr 23 1 _ comparison))
    (post-surjective 20 r (isConnectedFunSubtr 22 2 _ comparison)))))

  injective : isInjective (π'∘∙Hom 21 r)
  injective = post-injective 21 r comparison

private
  chart = compGroupEquiv (degree-basis 19) (BijectionIsoToGroupEquiv (bijIso (π'∘∙Hom 19 cover)
    (post-injective 19 cover (isConnectedFunSubtr 22 8 _ cover-connected))
    (post-surjective 19 cover (isConnectedFunSubtr 21 9 _ cover-connected))))

  abstract
    at-one : fst (fst chart) (pos 1) ≡ u
    at-one = cong (fst (π'∘∙Hom 19 cover)) (degree-basis-at-one 19) ∙ cong ∣_∣₂ (∘∙-idˡ cover)

    projection-path : projection ∘∙ cover ≡ adjoint
    projection-path = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt projects)

    mark : fst p u ≡ fst (A.down 19) CriticalEleven.Square.square
    mark = cong ∣_∣₂ projection-path ∙ DegreeRestriction.transposed R.W.w

abstract
  span : (x : fst D) → Σ[ n ∈ ℤ ] n ℤ[ D ]· u ≡ x
  span x = n , cong (n ℤ[ D ]·_) (sym at-one)
    ∙ sym (homPresℤ· (GroupEquiv→GroupHom chart) (pos 1) n)
    ∙ cong (fst (fst chart)) (rUnitℤ·ℤ n) ∙ secEq (fst chart) x
    where
    n : ℤ
    n = invEq (fst chart) x

  cancel : isInjective (Torsion.scale D c 2)
  cancel = I.cancel (invGroupEquiv chart)

  live : ¬ isInKer p u
  live t = CriticalEleven.Square.nonzero (sym (Iso.sec (fst (A.adj 19)) _)
    ∙ cong (fst (A.up 19)) (sym mark ∙ t) ∙ pres1 (snd (A.up 19)))

  twice : isInKer p (pos 2 ℤ[ D ]· u)
  twice = homPresℤ· p u (pos 2)
    ∙ cong (pos 2 ℤ[ π'Gr 19 Source ]·_) (cong ∣_∣₂ projection-path)
    ∙ DegreeRestriction.torsion

  null : ∣ R.W.w ∘∙ η 18 ∣₂ ≡ 1π' 22 → isInKer pη (ST.map (_∘∙ η 17) u)
  null t = J.commute projection u ∙ cong (fst (J.At.by Source)) mark
    ∙ sym (EtaAdjointBoundary.With.down (η 17) (S₊∙ 11) CriticalEleven.Square.square)
    ∙ cong (fst (A.down 20)) t ∙ pres1 (snd (A.down 20))

  prior : ((x : π' 22 (S₊∙ 11)) → isInKer (Pre.With.At.by (η 18) (S₊∙ 11)) x) →
    (x : π' 21 Source) → isInKer (E.At.by G) (fst (π'∘∙Hom 20 f) x)
  prior clear x = sym (E.commute f x) ∙ cong (fst (π'∘∙Hom 21 f))
    (cong (fst (E.At.by Source)) (sym (Iso.ret (fst (A.adj 20)) x))
      ∙ sym (EtaAdjointBoundary.With.down (η 18) (S₊∙ 11) (fst (A.up 20) x))
      ∙ cong (fst (A.down 21)) (clear (fst (A.up 20) x)) ∙ pres1 (snd (A.down 21)))
    ∙ pres1 (snd (π'∘∙Hom 21 f))

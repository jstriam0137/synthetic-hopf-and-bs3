{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthBoundary where

-- Exact order three for the suspension kernel is equivalent both to
-- vanishing of the connecting map and to its failure of surjectivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.Base using (coHomK)
open import StableStems.Vanishing using (fifth-stem)
open import SevenRestriction using (encode; u; letter; one)
open import SevenFibreHopf using (module Source)
import SevenRestriction as R
import SevenColumns
import SevenColumnsTest as Test
import SixLetterObstruction
import TorsionDetection
import TorsionRestriction
import SevenFibre
import JamesWordClasses
import JamesCupLift
import CyclicThree
import CyclicRestriction
import CyclicDetection
import SixLetterCyclic
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Algebra.Group.Morphisms using (isInIm; isSurjective; Ker; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; compGroupHom; isPropIsInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (finite-cover-bound)
import CyclicTests
import SixthFibre
open import Cubical.Foundations.Equiv using (secEq; rCancelIsEquiv; isPropIsEquiv; isEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Empty using (isProp⊥)
open IsGroupHom

private
  module W = JamesWordClasses.At 4
  module Cup = JamesCupLift.At 4
  X = S₊∙ 6
  B = π'Gr 15 X

E₆ = suspMapπ'Hom {A = S₊∙ 6} 15

K = kerGroup E₆
OrderThree = T.∥ GroupEquiv (ℤGroup/ 3) K ∥₁

private
  module Generate (G : Group₀) (f : GroupHom (ℤGroup/ 3) G)
    (s : isSurjective f) (nz : ¬ isContr (fst G)) where
    module G = GroupStr (snd G)
    first : ¬ (fst f (1 , tt) ≡ G.1g)
    first p = nz (G.1g , λ x → T.rec (G.is-set _ _) (λ { (v , t) → sym (null v) ∙ t }) (s x))
      where
      null : (i : fst (ℤGroup/ 3)) → fst f i ≡ G.1g
      null (0 , _) = pres1 (snd f)
      null (1 , _) = p
      null (2 , _) = pres· (snd f) (1 , tt) (1 , tt) ∙ cong₂ G._·_ p p ∙ G.·IdR _
      null (suc (suc (suc _)) , ())

    module Check = CyclicTests.Test.For 2 (1 , tt) (1 , tt) tt f first first
    equiv : isEquiv (fst f)
    equiv = snd (fst (Check.chart (finite-cover-bound (fst f) s)))

  abstract
    vanishing : isContr (π' 17 (Ω (S₊∙ 13)))
    vanishing = isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 12} 17)) (fifth-stem 6)

module On (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module F; module G; adj; project; include; H; chart; nontrivial)
  δ = G.B→fib 15
  Vanishes = (x : π' 17 F.fib) → isInKer δ x
  private
    module H = GroupStr (snd H)
    module V = GroupStr (snd K)
    abstract
      square : (x : fst B) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} 15 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      local : (x : fst B) → isInKer E₆ x → isInIm (G.fib→A 15) x
      local x q = G.Ker-A→B⊂Im-fib→A 15 x (T.rec (S.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (F.B→fib 15)) (isContr→isProp vanishing y _) ∙ pres1 (snd (F.B→fib 15)) })
        (F.Ker-fib→A⊂Im-B→fib 15 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ q) ∙ pres1 (snd (Source.down 15)))))

      killed : (x : fst H) → isInKer E₆ (fst (G.fib→A 15) x)
      killed x = square _ ∙ cong (Iso.fun adj)
        (cong (fst project) (G.Im-fib→A⊂Ker-A→B 15 _ T.∣ x , refl ∣₁) ∙ pres1 (snd project))
        ∙ pres1 (snd (Source.adj 15))

  projection : GroupHom H K
  fst projection x = fst (G.fib→A 15) x , killed x
  snd projection = makeIsGroupHom λ x y → kerGroup≡ E₆ (pres· (snd (G.fib→A 15)) x y)

  abstract
    onto : isSurjective projection
    onto (x , q) = T.map (λ { (u , e) → u , kerGroup≡ E₆ e }) (local x q)

    contractible : isSurjective δ → isContr (fst K)
    contractible surj = V.1g , λ x → T.rec (V.is-set _ _) (λ { (v , r) → sym
      (kerGroup≡ E₆ (G.Im-B→fib⊂Ker-fib→A 15 v (surj v))) ∙ r }) (onto x)

    surjective : isContr (fst K) → isSurjective δ
    surjective c y = G.Ker-fib→A⊂Im-B→fib 15 y (cong fst (isContr→isProp c
      (fst projection y) V.1g))

    equivalent : ¬ isSurjective δ → isEquiv (fst projection)
    equivalent nz = T.rec (isPropIsEquiv _) (λ e →
      rCancelIsEquiv (fst projection) (fst (fst e))
        (Generate.equiv K (compGroupHom (GroupEquiv→GroupHom e) projection)
          (λ x → T.map (λ { (v , t) → invEq (fst e) v ,
            cong (fst projection) (secEq (fst e) v) ∙ t }) (onto x)) (nz ∘ surjective)) (snd (fst e))) chart

    vanishes : ¬ isSurjective δ → Vanishes
    vanishes nz x = sym (retEq e _) ∙ cong (invEq e)
      (kerGroup≡ E₆ (G.Im-B→fib⊂Ker-fib→A 15 _ T.∣ x , refl ∣₁) ∙ sym (pres1 (snd projection)))
      ∙ retEq e _
      where
      e : fst H ≃ fst K
      e = fst projection , equivalent nz

    fails : Vanishes → ¬ isSurjective δ
    fails zero surj = nontrivial (H.1g , λ x → T.rec (H.is-set _ _)
      (λ { (v , e) → sym (zero v) ∙ e }) (surj x))

    classify : Vanishes → OrderThree
    classify z = T.map (λ e →
      ((fst projection ∘ fst (fst e)) , snd (compEquiv (fst e) (fst projection , equivalent (fails z)))) ,
      snd (compGroupHom (GroupEquiv→GroupHom e) projection)) chart
      where open import Cubical.Foundations.Equiv using (compEquiv)

    criterion : OrderThree → ¬ isSurjective δ
    criterion order surj = T.rec isProp⊥ (λ e → snotz (cong fst
      (sym (retEq (fst e) (1 , tt)) ∙ cong (invEq (fst e))
        (isContr→isProp (contractible surj) _ _) ∙ retEq (fst e) (0 , tt)))) order
      where open import Cubical.Data.Nat.Properties using (snotz)

    sharp : OrderThree ≡ Vanishes
    sharp = hPropExt T.squash₁ (isPropΠ (λ _ → H.is-set _ _)) (vanishes ∘ criterion) classify

    sharp' : OrderThree ≡ (¬ isSurjective δ)
    sharp' = hPropExt T.squash₁ (isProp¬ _) criterion (classify ∘ vanishes)

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaZero where

-- Right multiplication by η kills the entire nineteenth stem.
-- The two bracket shuffles land in the fifth and sixth stems.
-- The latter contributes σ²ν², which vanishes by σν = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (module Compare)
open import MarkedSixth using (sixth-stem)
open import HigherBinary using (module Stem19)
open import HopfWitnesses using (η₆₀; ν₆₀; ν₆₁)
open import NuStarNu using (ν₆₃)
open import NineteenExponent using (A; module P)
open import NineteenMarked using (ξ)
open NineteenMarked.EtaReading using (η₆₄)
open import RhoNuBracket using (module Entry)
open import BarSigmaAxis using (sq)
open import BarSigmaChoice using (σ̄)
import KappaNuSphere as K
import KappaNuSquare as N
import BarSigmaLive
import VanishingClient
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle
import TodaIndeterminacy
import CyclicAxes
open ST using (∣_∣₂)
open IsGroupHom

X = Stem.G 19 25
Y = Stem.G 20 24
by-eta = Pre.With.At.by η₆₄ (S₊∙ 46)

private
  module B = GroupStr (snd Y)
  module H = GroupStr (snd (Stem.G 1 62))
  module L = GroupStr (snd Stem19.L)
  module F = CyclicAxes.With 6 0 NineteenMarked.chart
  apply = compGroupHom P.put by-eta
  η₆₅ = suspMap 64 η₆₄
  ν² = ∣ ν₆₀ ∘∙ ν₆₃ ∣₂
  post = π'∘∙Hom 65 sq

  abstract
    factors : (v : fst K.X) → ν² ≡ 1π' 66 →
      fst N.by-nu (fst K.by-nu v) ≡ 1π' 66
    factors = ST.elim (λ _ → isProp→isSet
      (Cubical.Foundations.HLevels.isPropΠ λ _ → ST.squash₂ _ _))
      λ u h → cong ∣_∣₂ (∘∙-assoc u ν₆₀ ν₆₃)
        ∙ cong (fst (π'∘∙Hom 65 u)) h ∙ pres1 (snd (π'∘∙Hom 65 u))

    square : isInKer post ν²
    square = cong ∣_∣₂ (sym (∘∙-assoc sq ν₆₀ ν₆₃))
      ∙ cong (fst N.by-nu) (cong (fst K.by-nu) (sym K.square) ∙ K.vanishes)
      ∙ pres1 (snd N.by-nu)

    cases : (v : π' 66 (S₊∙ 60)) → (v ≡ 1π' 66) ⊎ (v ≡ fst (fst (sixth-stem 52)) (1 , tt))
    cases v = subst (λ y → (y ≡ 1π' 66) ⊎ (y ≡ fst (fst e) (1 , tt)))
      (secEq (fst e) v) (ℤ/2-elim {A = λ i → (fst (fst e) i ≡ 1π' 66) ⊎
        (fst (fst e) i ≡ fst (fst e) (1 , tt))}
        (inl (pres1 (snd e))) (inr refl) (invEq (fst e) v))
      where
      e : GroupEquiv (ℤGroup/ 2) (Stem.G 6 52)
      e = sixth-stem 52

    eta-period : Op.twice (Stem.G 1 62) ∣ η₆₅ ∣₂ ≡ 1π' 66
    eta-period = cong (∣ η₆₅ ∣₂ H.·_) (sym (H.·IdR ∣ η₆₅ ∣₂))
      ∙ Chart.period 1 _ (first 62) ∣ η₆₅ ∣₂

    twice : (x : fst X) → Op.twice Y (fst by-eta x) ≡ 1π' 66
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      sym (pres· (snd (π'∘∙Hom 65 g)) ∣ η₆₅ ∣₂ ∣ η₆₅ ∣₂)
        ∙ cong (fst (π'∘∙Hom 65 g)) eta-period ∙ pres1 (snd (π'∘∙Hom 65 g))

    invisible : (x : fst X) → isInKer P.binary x → isInKer by-eta x
    invisible x h = T.rec (B.is-set _ _) (λ { (v , _ , p) →
      cong (fst by-eta) (sym p) ∙ pres· (snd by-eta) v v ∙ twice v }) (BarSigmaLive.divides x h)

    listed : ν² ≡ fst (fst (sixth-stem 52)) (1 , tt)
    listed = choose (cases ν²)
      where
      choose : (ν² ≡ 1π' 66) ⊎ (ν² ≡ fst (fst (sixth-stem 52)) (1 , tt)) →
        ν² ≡ fst (fst (sixth-stem 52)) (1 , tt)
      choose (inl z) = Empty.rec (N.nonzero (factors K.F.kappa-at z))
      choose (inr p) = p

    kills : (x : π' 66 (S₊∙ 60)) → isInKer post x
    kills x = decide (cases x)
      where
      decide : (x ≡ 1π' 66) ⊎ (x ≡ fst (fst (sixth-stem 52)) (1 , tt)) → isInKer post x
      decide (inl p) = cong (fst post) p ∙ pres1 (snd post)
      decide (inr p) = cong (fst post) (p ∙ sym listed) ∙ square

  module Long (f : S₊∙ 61 →∙ S₊∙ 46) where
    module S = NineSpectrumShuffle.At f Entry.eight Entry.β η₆₄
    abstract
      right : T.∥ S.R.Right ∥₁
      right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (VanishingClient.fourth 55)
        ∣ Entry.β ∘∙ η₆₄ ∣₂ (1π' 65))

      zero : S.L.InBracket ξ → isInKer by-eta ξ
      zero m = S.on-classes (isConnectedSubtr 3 44 (sphereConnected 46)) ξ (1π' 66)
        m right (λ q r → isContr→isProp (VanishingClient.fifth 54) _ _)
        ∙ cong B.inv (pres1 (snd (π'∘∙Hom 65 f))) ∙ GroupTheory.inv1g Y

  module S = NineSpectrumShuffle.At sq η₆₀ ν₆₁ η₆₄
  abstract
    right : T.∥ S.R.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (VanishingClient.fourth 55)
      ∣ ν₆₁ ∘∙ η₆₄ ∣₂ (1π' 65))

abstract
  long : isInKer by-eta ξ
  long = T.rec (B.is-set _ _) (λ { (v , _ , m) → Long.zero v
    (transport (sym (TodaIndeterminacy.Spheres.agree v Entry.eight Entry.β ξ)) m) })
    NineteenMarked.member

  short : isInKer by-eta σ̄
  short = T.rec2 (B.is-set _ _) (λ { (p , q , e) r →
    cong (fst by-eta) (sym e) ∙ S.With.shuffle p q r (isConnectedSubtr 3 44 (sphereConnected 46))
      ∙ cong B.inv (kills (S.R.value q r)) ∙ GroupTheory.inv1g Y })
    BarSigmaChoice.member right

  binary-zero : (x : fst A) → isInKer apply x
  binary-zero x = F.Map.second apply
      (cong (fst by-eta) (cong (fst P.put) NineteenMarked.first ∙ NineteenMarked.read) ∙ long)
      (cong (fst by-eta) (cong (fst P.put) NineteenMarked.second ∙ BarSigmaChoice.read) ∙ short)
      x ∙ rUnitℤ· Y (pos (F.j x))

  zero : (x : fst X) → isInKer by-eta x
  zero x = Compare.equal P.binary by-eta invisible x (fst P.put (fst P.binary x))
    (sym (cong fst (retEq (fst P.chart) (fst P.binary x , L.1g)))) ∙ binary-zero (fst P.binary x)

open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import SpectrumCharts using (G; class; from-base)
open import SpectrumPairings using (read; module Pair)
open import ReadSuspensions using (on-class)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (iterate)
import IndexedSuspensions as I

module Section (k : ℕ) where
  up = read 19 (suc k) 25
  right-η = read 1 (19 + k) 61
  target = read 20 k 24
  module Pairing = Pair 63 64 (S₊∙ 46) up right-η (invGroupEquiv target)
  η = class 1 (19 + k) η₃
  product = Pairing.by-right η

  private
    abstract
      right-class : fst (fst right-η) η ≡ ∣ η₆₄ ∣₂
      right-class = I.Classes.unpack 64 63 (fst (fst right-η) η)
        (fst (iterate 3 2 61) (invEq (fst (from-base 1 (19 + k))) η))
        (I.through 1 0 61 (invEq (fst (from-base 1 (19 + k))) η))
        ∙ on-class 3 2 61 (from-base 1 (19 + k)) η₃

  abstract
    vanishes : (x : fst (G 19 (suc k))) → isInKer product x
    vanishes x = reduce (fst (fst up) x) refl
      where
      reduce : (v : fst X) → fst (fst up) x ≡ v → isInKer product x
      reduce = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Op.is-set (G 20 k) _ _))
        (λ v p → Pairing.evaluate x η v η₆₄ p right-class
          ∙ cong (invEq (fst target)) (zero ∣ v ∣₂) ∙ pres1 (snd (invGroupEquiv target)))

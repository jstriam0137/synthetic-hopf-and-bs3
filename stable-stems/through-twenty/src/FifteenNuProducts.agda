{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenNuProducts where

module Ternary where
  -- The ternary part is already detected on S⁵. In that dimension
  -- the α₁-product theorem kills 16ν, which acts as ν on 3-torsion.
  -- The prime 5 contributes nothing because ν has order 24.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr; 1π')
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Range using (module Stem)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import SuspensionComposition using (iterate; raise; S)
  open import ThreeByThree using (send; Period)
  import IndexedSuspensions as I
  import ReadPrecomposition
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)
  open IsGroupHom
  X = Stem.G 15 29
  Y = Stem.G 18 26
  U = π'Gr 19 (S₊∙ 5)

  TernaryLift : Type
  TernaryLift = (x : fst X) → Period 3 X x →
    Σ[ u ∈ fst U ] Period 3 U u × (fst (iterate 19 4 41) u ≡ x)

  Bottom : Type
  Bottom = (x : fst (Stem.G 15 0)) → Period 3 (Stem.G 15 0) x →
    Σ[ u ∈ fst U ] Period 3 U u × (fst (iterate 19 4 12) u ≡ x)

  private
    e = Stem.stabilize 15 29
    back = GroupEquiv→GroupHom (invGroupEquiv e)
  abstract
    combine : (m d k j : ℕ) (u : fst (π'Gr m (S d))) →
      I.Classes.pack ((j + k) + m) ((j + k) + d) (fst (iterate m d (j + k)) u) ≡
      I.Classes.pack (j + (k + m)) (j + (k + d))
        (fst (iterate (k + m) (k + d) j) (fst (iterate m d k) u))
    combine m d k zero u = refl
    combine m d k (suc j) u = cong I.Classes.step (combine m d k j u)

    rise : Bottom → TernaryLift
    rise bottom x p = let y = fst back x
                          u , t , hit = bottom y (send {n = 3} back x p)
                      in u , t ,
        I.Classes.unpack 60 45 (fst (iterate 19 4 41) u)
          (fst (iterate 31 16 29) (fst (iterate 19 4 12) u)) (combine 19 4 12 29 u)
        ∙ cong (fst (iterate 31 16 29)) hit
        ∙ sym (I.Classes.unpack 60 45 (fst (fst e) y)
          (fst (iterate 31 16 29) y) (I.through 15 0 29 y))
        ∙ secEq (fst e) x

  module At (ν : S₊∙ 7 →∙ S₊∙ 4) (α : S₊∙ 23 →∙ S₊∙ 20)
    (eq : ∣ α ∣₂ ≡ pos 16 ℤ[ Stem.G 3 15 ]· ∣ raise 6 3 16 ν ∣₂)
    (test : (v : fst U) → Period 3 U v → ST.map (_∘∙ α) v ≡ 1π' 23)
    (order : Period 24 (Stem.G 3 56) ∣ raise 6 3 57 ν ∣₂) (onto : TernaryLift) where
    right = Pre.With.At.by (raise 6 3 56 ν) (S₊∙ 46)
    ν₆₁ = raise 6 3 57 ν
    private
      Z = π'Gr 22 (S₊∙ 5)
      ν₂₀ = raise 6 3 16 ν
      pre = Pre.With.At.by (raise 6 3 15 ν) (S₊∙ 5)
      module R = ReadPrecomposition.Pre 22 19 4 ν₂₀
      E = iterate 19 4 41
      V = iterate 22 4 41
      abstract
        scale : (u : fst U) → ST.map (_∘∙ α) u ≡ pos 16 ℤ[ Z ]· fst pre u
        scale = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong (fst (π'∘∙Hom 22 g)) (eq)
            ∙ homPresℤ· (π'∘∙Hom 22 g) ∣ ν₂₀ ∣₂ (pos 16)

        bottom : (u : fst U) → Period 3 U u → isInKer pre u
        bottom u p = sym (snd (inverse 3 16 1 5 refl) Z _ (send {n = 3} pre u p))
          ∙ cong (pos 1 ℤ[ Z ]·_) (sym (scale u) ∙ test u p) ∙ rUnitℤ· Z (pos 1)

        raised : ν₆₁ ≡ raise 22 19 41 ν₂₀
        raised = I.Maps.unpack 63 60 ν₆₁ (raise 22 19 41 ν₂₀) (I.combine 6 3 16 41 ν)

        natural : (u : fst U) → fst right (fst E u) ≡ fst V (fst pre u)
        natural u = cong (λ z → ST.map (_∘∙ z) (fst E u)) raised ∙ sym (R.natural 41 u)

        period : (x : fst X) → Period 24 Y (fst right x)
        period = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          send {n = 24} (π'∘∙Hom 63 g) ∣ ν₆₁ ∣₂
            order

    abstract
      ternary : (x : fst X) → Period 3 X x → isInKer right x
      ternary x p = let u , t , hit = onto x p in
        cong (fst right) (sym hit) ∙ natural u ∙ cong (fst V) (bottom u t) ∙ pres1 (snd V)

      odd : (x : fst X) → Period 15 X x → isInKer right x
      odd x p = sym (snd (inverse 5 24 4 19 refl) Y _ five)
        ∙ cong (pos 4 ℤ[ Y ]·_) (period x) ∙ rUnitℤ· Y (pos 4)
        where
        five : Period 5 Y (fst right x)
        five = sym (homPresℤ· right x (pos 5))
          ∙ ternary _ (sym (multiply X x 3 5) ∙ p)

module Odd where
  -- Transfer the ternary product theorem on S⁵ to the stable group.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Third using (third-stem; generator)
  open import StableStems.Range using (module Stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspensionComposition using (iterate; raise)
  open import ThreeByThree using (send)
  open import HopfWitnesses using (ν; ν₆₁)
  import EighteenAlphaProducts as Alpha
  import FifteenCubic as Three
  import FifteenThird as Low
  import FifteenFifth as Five
  import BetaOne as B

  -- Compare the two suspension conventions before instantiating the
  -- index, to avoid unfolding a long chain of iterated suspensions.
  abstract
    aligned : (k : ℕ) → generator k ≡ raise 6 3 (suc k) ν
    aligned zero = refl
    aligned (suc k) = cong (suspMap (Stem.index 3 k)) (aligned k)

  private
    abstract
      alpha : ∣ B.α₁ 15 ∣₂ ≡ pos 16 ℤ[ Stem.G 3 15 ]· ∣ raise 6 3 16 ν ∣₂
      alpha = B.α₁-class 15 ∙ cong (pos 16 ℤ[ Stem.G 3 15 ]·_) (cong ∣_∣₂ (aligned 15))

      raises : (x : fst Low.G) → fst (iterate 19 4 12) (fst Five.E² x) ≡ fst Three.E¹⁴ x
      raises x = refl

      bottom : Ternary.Bottom
      bottom x p = fst Five.E² (fst a) , send {n = 3} Five.E² (fst a) (snd a) ,
        raises (fst a) ∙ cong fst (secEq (fst Three.equivalence) v)
        where
        v : fst Three.Primary.group
        v = x , p
        a : fst Low.Primary.group
        a = invEq (fst Three.equivalence) v

  open Ternary.At ν (B.α₁ 15) alpha Alpha.right-product
    (Chart.period 23 _ (third-stem 56) ∣ ν₆₁ ∣₂) (Ternary.rise bottom) public using (ternary; odd)

module Maps where
  -- The full products of stems 3 and 15 vanish in both orders.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom; -π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; makeIsGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Range using (module Stem)
  open import StableStems.Third using (third-stem; third-stem-at-one)
  import CyclicDetermination
  open import StablePrecomposition using (module StableRight)
  open import HopfWitnesses using (ν₆₁)
  open import ThreeByThree using (send; Period)
  open import FifteenPrimary using (K; L; module Sphere)
  open import FifteenNuBinary public using (X; Y; post; up; left; right; interchange; ρ₂; ρ₂ν; νρ₂)
  open FifteenNuBinary.Shuffle using (ν₄₃)
  open import RhoOrder using (ρ)
  import FifteenOdd
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module A = GroupStr (snd K)
    module B = GroupStr (snd L)
    module C = GroupStr (snd Y)
    module H = Stem 18
    e = compGroupEquiv (compGroupEquiv (H.step 23) (H.step 24)) (H.step 25)
    chart = Sphere.chart
    action = compGroupHom (GroupEquiv→GroupHom chart) right
    incl : GroupHom L (Stem.G 15 0)
    incl = fst , makeIsGroupHom (λ _ _ → refl)
    other : GroupHom L X
    other = compGroupHom ((λ l → A.1g , l) , makeIsGroupHom
      (λ l m → ≡-× (sym (A.·IdR _)) refl)) (GroupEquiv→GroupHom chart)
    module D = CyclicDetermination.At 22 (third-stem 56) ∣ ν₆₁ ∣₂ (third-stem-at-one 56 ∙ cong ∣_∣₂ (Odd.aligned 56))
    module F = CyclicDetermination.At 22 (third-stem 38) ∣ ν₄₃ ∣₂ (third-stem-at-one 38 ∙ cong ∣_∣₂ (Odd.aligned 38))

    abstract
      period : (l : fst L) → Period 15 L l
      period l = Σ≡Prop (λ _ → T.squash₁)
        (homPresℤ· incl l (pos 15) ∙ FifteenOdd.exponent l)

      split : (k : fst K) (l : fst L) → isInKer action (k , l)
      split k l = cong (fst action) (≡-× (sym (A.·IdR k)) (sym (B.·IdL l)))
        ∙ pres· (snd action) (k , B.1g) (A.1g , l)
        ∙ cong₂ C._·_ (FifteenNuBinary.by-nu k)
          (Odd.odd (fst other l) (send {n = 15} other l (period l))) ∙ C.·IdR _

  abstract
    by-nu : (x : fst X) → isInKer right x
    by-nu x = let k , l = invEq (fst chart) x in
      cong (fst right) (sym (secEq (fst chart) x)) ∙ split k l

    nu-by : (x : fst X) → isInKer post x
    nu-by x = sym (retEq (fst e) v) ∙ cong (invEq (fst e))
      (sym (GroupTheory.invInv Y (fst up v)) ∙ cong (-π' 63)
        (sym (interchange x) ∙ by-nu x) ∙ GroupTheory.inv1g Y ∙ sym (pres1 (snd up)))
      ∙ retEq (fst e) (1π' 61)
      where
      v : fst (H.G 23)
      v = fst post x

    ρν : fst right ρ ≡ 1π' 64
    ρν = by-nu ρ

    νρ : fst post ρ ≡ 1π' 61
    νρ = nu-by ρ

    fifteen-three : (g : S₊∙ 61 →∙ S₊∙ 46) (x : π' 64 (S₊∙ 61)) →
      isInKer (π'∘∙Hom 63 g) x
    fifteen-three g = D.zero (π'∘∙Hom 63 g) (by-nu ∣ g ∣₂)

    three-fifteen : (g : S₊∙ 61 →∙ S₊∙ 46) (x : π' 46 (S₊∙ 43)) →
      ST.map (_∘∙ g) x ≡ 1π' 61
    three-fifteen g = F.zero (StableRight.precompose 15 29 g (S₊∙ 43)) (nu-by ∣ g ∣₂)

-- The (15,3) and (3,15) pairings in every section retaining degree 18.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import SpectrumCharts using (G)
open SpectrumCharts.Products using (zero-class)
open import SpectrumPairings using (read)
open import PairingZero using (module At)

module Section (k : ℕ) where
  module By15 = At 59 62 (S₊∙ 46) (read 15 (3 + k) 29) (read 3 (15 + k) 55)
    (invGroupEquiv (read 18 k 26))
  module By3 = At 44 59 (S₊∙ 43) (read 3 (15 + k) 38) (read 15 (3 + k) 28)
    (invGroupEquiv (read 18 k 23))

  abstract
    zero-15 : (x : fst (G 15 (3 + k))) (y : fst (G 3 (15 + k))) →
      By15.product x y ≡ zero-class 18 k
    zero-15 = By15.zero (λ f g → Maps.fifteen-three f ∣ suspMap 62 g ∣₂)

    zero-3 : (x : fst (G 3 (15 + k))) (y : fst (G 15 (3 + k))) →
      By3.product x y ≡ zero-class 18 k
    zero-3 = By3.zero (λ f g → Maps.three-fifteen (suspMap 59 g) ∣ f ∣₂)

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenFifth where

-- Double suspension π₁₈(S³) → π₂₀(S⁵) induces an equivalence
-- on full 3-primary subgroups. The marked generator is E²α.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module FifthJamesEntrance where
  -- The entrance S³ → ΩJ₂(S⁴) has binary kernel in degrees
  -- 17 and 18 and binary cokernel in degree 18.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.JamesReading using (module M)
  open import RimSpheres using (Bounds)
  open import ThirdProductDeath using (Kills)
  open import RimArmKernel using (W)
  open import RimProjectionBound using (F; Witness; module A)
  import RimProjectionBound
  import UnstableQuaternion as Split
  import CayleyDicksonPointedProjection as Hopf
  open IsGroupHom

  module Entry (n : ℕ) where
    D = π'Gr n (S₊∙ 3)
    G = π'Gr (suc n) (S₊∙ 4)
    V = π'Gr (suc n) M.stage
    E = suspMapπ'Hom {A = S₊∙ 3} n
    i = M.Q.A→B (suc n)
    h = compGroupHom E i
    private
      module S₀ = Split.Given Hopf.projection-pointed Hopf.Q.fibre-merely-pointed-sphere n
      e = fst S₀.splitting
      module X = GroupStr (snd G)
      module Z = GroupStr (snd S₀.B)

    abstract
      injective : (x : fst D) → isInKer E x → x ≡ 1π' (suc n)
      injective x p = cong snd (sym (retEq e (Z.1g , x)) ∙ cong (invEq e)
        (S₀.formula Z.1g x ∙ cong₂ X._·_ (pres1 (snd S₀.post)) p
          ∙ sym (cong₂ X._·_ (pres1 (snd S₀.post)) (pres1 (snd E)))
          ∙ sym (S₀.formula Z.1g (1π' _))) ∙ retEq e (Z.1g , 1π' (suc n)))

      onto : isContr (fst S₀.B) → isSurjective E
      onto c x = T.∣ snd (invEq e x) , sym (X.·IdL _) ∙ cong (X._· fst E (snd (invEq e x)))
        (sym (pres1 (snd S₀.post)) ∙ cong (fst S₀.post) (isContr→isProp c _ _))
          ∙ sym (S₀.formula _ _) ∙ secEq e x ∣₁

  module L = Entry 16
  module H = Entry 17
  record Regular : Type₀ where
    field
      lower-kernel : (x : fst L.D) → isInKer L.h x → pos 64 ℤ[ L.D ]· x ≡ 1π' 17
      upper-kernel : (x : fst H.D) → isInKer H.h x → pos 256 ℤ[ H.D ]· x ≡ 1π' 18
      upper-image : (x : fst H.V) → isInIm H.h (pos 64 ℤ[ H.V ]· x)

  module At (h : W →∙ F) (e : Witness h) (b : Bounds) (onto : isSurjective A.rise)
      (seven : isContr (π' 19 (S₊∙ 7))) (mix : Kills (S₊∙ 6)) (sq : Kills (S₊∙ 9)) where
    private
      module P = RimProjectionBound.At h e b
      low = P.eighteen onto
      high = P.nineteen seven mix sq
      p = M.Q.fib→A 17
      q = M.Q.fib→A 18
      r = M.Q.B→fib 17

    abstract
      regular : Regular
      Regular.lower-kernel regular x t = L.injective _ (homPresℤ· L.E x (pos 64)
        ∙ T.rec (S.squash₂ _ _) (λ { (v , u) → cong (pos 64 ℤ[ L.G ]·_) (sym u)
          ∙ sym (homPresℤ· p v (pos 64))
          ∙ cong (fst p) (low v T.∣ x , sym u ∣₁) ∙ pres1 (snd p) })
          (M.Q.Ker-A→B⊂Im-fib→A 17 (fst L.E x) t))
      Regular.upper-kernel regular x t = H.injective _ (homPresℤ· H.E x (pos 256)
        ∙ T.rec (S.squash₂ _ _) (λ { (v , u) → cong (pos 256 ℤ[ H.G ]·_) (sym u) ∙ high v })
          (M.Q.Ker-A→B⊂Im-fib→A 18 (fst H.E x) t))
      Regular.upper-image regular x = T.rec T.squash₁ (λ { (z , s) →
        T.map (λ { (w , l) → w , cong (fst H.i) l ∙ s }) (H.onto seven z) })
        (M.Q.Ker-B→fib⊂Im-A→B 17 _ (homPresℤ· r x (pos 64)
          ∙ low _ T.∣ 1π' 17 , pres1 (snd L.E) ∙ sym (M.Q.Im-B→fib⊂Ker-fib→A 17 _ T.∣ x , refl ∣₁) ∣₁))

private module FifthCubicComparison where
  -- A lost 3-class in degree seventeen witnesses divisibility of
  -- double suspension on the next diagonal.
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ThreeByThree using (Period; Reflects)
  open import ChosenCharts using (C)
  open import PrimaryHeight using (Threshold; cancel)
  open import RelativeMultiple using (Killed)
  open import MultipleLift using (Divides)
  open FifthJamesEntrance using (Regular; module L; module H)
  open import FifthCubicInvariant using (James; Agreement; exists)
  open import FifthCubicFibre using (Over)
  import FifthCubicBridge as Bridge
  import TorsionLifts
  import CoprimeComparison
  import JamesPrimeStep
  module A = JamesPrimeStep.At 2 16

  module From (regular : Regular) (small : Threshold 3 27 L.V)
    (z : fst L.D) (t : Period 3 L.D z) (nz : ¬ (z ≡ 1π' 17)) (lost : isInKer A.E² z)
    (cyclic : GroupEquiv (C 240) (π'Gr 19 (S₊∙ 13))) (two : Killed 2 (π'Gr 20 (S₊∙ 13))) where
    private
      module R = CoprimeComparison.Along 3 (π'-comm 16 {A = S₊∙ 3}) H.h
        using (kernel; saturated; square)

      abstract
        detect : Reflects 3 L.h
        detect x e p = cancel {L.D} 3 64 (inverse 3 64 1 21 refl) x e (Regular.lower-kernel regular x p)

        divide : Divides 3 H.h
        divide = R.square (R.kernel 256 (inverse 256 3 171 2 refl) (Regular.upper-kernel regular))
          (R.saturated 64 1 21 refl (Regular.upper-image regular))

    module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
      module B = Bridge.On.By h a s e using (module J; j; same)
      module P = A.Over.ByMap 11 h B.j B.same using (module Lost; bottom; square)
      module Boundary = P.Lost z t nz lost detect 27 small
        (TorsionLifts.cubic P.bottom (B.J.divides 14 0 refl)) using (reflect)

      abstract
        square : Divides 3 A.step
        square = P.square 2 (inverse 2 3 1 1 refl) two
          (Boundary.reflect 239 80 refl (inverse 3 80 2 53 refl) cyclic) divide (B.J.divides-through 15 0 refl)

    abstract
      square : Divides 3 A.step
      square x y p = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
        (λ { (s , e) → On.square h a s e x y p }) (Bridge.On.marked h a) }) exists

private module FifthEntranceComplete where
  -- The two-axis argument with the actual synthetic delooping of S³.
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import StemSeven.Cyclic120 using (module Chart)
  open import UnstableClient using (nine-three)
  open import RimSpheresComplete using (bounds)
  open import RimProjectionBound using (F; Witness)
  open import RimPairConnected using (module Pair)
  open import RimAxisCover using (Covers; cover)
  open FifthJamesEntrance using (Regular; module At)
  open import EleventhDescent using (onto-six)
  open import TwelfthIntegral using (seven)
  import SyntheticGeometry.BS3.SyntheticS3Delooping as B
  import ThirdProductDeath

  private
    module K = ThirdProductDeath.At.With B.BS3∙ B.sphere-to-loops seven bounds (Chart.period 2 _ nine-three)
      using (mixed; square)

    witness : (v : S₊∙ 10 →∙ F) → Covers v → Witness (Pair.f v)
    Witness.left (witness v c) = refl
    Witness.low (witness v c) = Covers.eighteen c
    Witness.high (witness v c) = Covers.nineteen c

    abstract
      result : T.∥ Regular ∥₁
      result = T.map (λ { (v , c) → At.regular (Pair.f v) (witness v c) bounds onto-six seven K.mixed K.square })
        (cover bounds)

  abstract
    regular : Regular
    Regular.lower-kernel regular x t = T.rec (S.squash₂ _ _) (λ r → Regular.lower-kernel r x t) result
    Regular.upper-kernel regular x t = T.rec (S.squash₂ _ _) (λ r → Regular.upper-kernel r x t) result
    Regular.upper-image regular x = T.rec T.squash₁ (λ r → Regular.upper-image r x) result

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StableStems.SeventhRange using (seventh-stem)
open import EighthClassification using (eighth-stem)
open import TenthComplete using (module Lower)
open import UnstableClient using (quaternionic)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced; module Along)
open import ChosenCharts using (C)
open import ElevenThreePrimary using (Root; roots)
open import ThirdCubicInvariant using (James; Agreement)
open import ThirdCubicValue using (Element)
open import FourteenThirdComplete using (element) renaming (module Mark to Lost)
open import FourteenFifthComplete using (double-three)
open FifthEntranceComplete using (regular)
open import RimPairConnected using (module Pair)
open import RimThreeHeight using (Covers)
open import FifthPrimaryInputs using (height; two)
open FifthCubicComparison using (module From; module A)
import FourteenThirdIntegral
import FibreSeventeen
import FifteenThird as X

G = π'Gr 19 (S₊∙ 5)
comm = π'-comm 18 {A = S₊∙ 5}
module Primary = Torsion G comm 3
E² = A.step

private
  abstract
    cover : Covers
    cover x = T.map (λ { (v , t) → π'∘∙Hom 16 (Pair.f v) , t x }) FibreSeventeen.cover

  module At (w : Root) = From regular
    (height Lower.seventeen-seven (seventh-stem 1) (quaternionic 16)
      (Element.exponent (element w)) FourteenThirdIntegral.exponent cover)
    (Lost.value w) (Lost.period w) (Lost.nonzero w) (double-three (Lost.value w))
    (seventh-stem 4) (two (eighth-stem 3))

abstract
  square : Divides 3 E²
  square x y p = T.rec T.squash₁ (λ w → At.square w x y p) roots

private module P = Along 3 X.comm comm E² square X.reduced using (equivalence; target)

reduced : Reduced 3 G
reduced = P.target

equivalence : GroupEquiv X.Primary.group Primary.group
equivalence = P.equivalence

chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
chart = T.map (λ e → compGroupEquiv e equivalence) X.chart

module Mark (w : Root) (h : James) (a : Agreement h) where
  module U = X.Mark w h a using (chart; α)
  generator = fst E² U.α
  marked : GroupEquiv (C 3) Primary.group
  marked = compGroupEquiv U.chart equivalence
  abstract
    one : fst (fst (fst marked) (1 , tt)) ≡ generator
    one = cong (fst E²) (GroupStr.·IdR (snd X.G) U.α)

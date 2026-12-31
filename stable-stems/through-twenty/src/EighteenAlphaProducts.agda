{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenAlphaProducts where

-- Both ternary products in π₂₃(S⁵) vanish, independently of the
-- choice of generators of the two order-three subgroups.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import ThreeByThree using (send; Period)
open import EighteenLeftProduct using (X; post)

private module EighteenAlphaProjection where
  -- A ternary value in the image of α₁(5) : π₂₃(S⁸) → π₂₃(S⁵)
  -- is already detected on the suspension of the ternary line of S³.
  -- The octonionic summand from S¹⁵ has exponent two.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ChosenCharts using (C; _⊕_)
  open import SplitKernel using (Klein)
  open import PeriodCharts using (along; both; period)
  open import RelativeMultiple using (Killed)
  open import FifteenSevenLower using (A; B₇; two; back)
  open import FifteenOctonionCoordinates using (E₇; put; trace; decompose)
  open import AlphaFourBracket using (G)
  open import AlphaFourRise using (G₈; E⁵)
  import FifteenThird as Three
  import FifteenFifth as Five
  import FifteenSeventh as Seven
  import FifteenMiddle
  import TernaryLine
  open IsGroupHom

  left = compGroupHom E⁵ post

  private
    module D = GroupStr (snd G₈)
    module H = GroupStr (snd X)
    module U = TernaryLine.At G Three.comm using (module Read)
    e = compGroupEquiv Five.equivalence Seven.equivalence

    abstract
      short : Killed 120 G₈
      short y = T.rec (S.squash₂ _ _) (λ c → along 120 c
        (both {Klein} {_} 120 plane (both {Klein} {_} 120 plane
          (both {C 8 ⊕ C 2} {C 3 ⊕ C 5} 120
            (both {C 8} {C 2} 120 (period 7 15) bit)
            (both {C 3} {C 5} 120 (period 2 40) (period 4 24))))) y)
        FifteenMiddle.twenty-three-eight
        where
        bit : Killed 120 (C 2)
        bit = period 1 60
        plane : Killed 120 Klein
        plane = both {C 2} {C 2} 120 bit bit

      from-three : (y : fst G₈) → Period 3 G₈ y →
        Σ[ x ∈ fst Three.Primary.group ] fst E⁵ (fst x) ≡ y
      from-three y per = invEq (fst e) v ,
        cong (fst E₇) (cong fst (secEq (fst e) v))
          ∙ sym (decompose y ∙ cong (D._· fst E₇ (fst back y)) (cong (fst put) z ∙ pres1 (snd put))
            ∙ D.·IdL _)
        where
        v : fst Seven.Primary.group
        v = fst back y , send {n = 3} back y per
        z : fst trace y ≡ 1π' 23
        z = sym (GroupStr.·IdR (snd A) _) ∙ cong (GroupStr._·_ (snd A) _) (sym (two _))
          ∙ send {n = 3} trace y per

  module From (x : fst G) (per : Period 3 G x) (live : ¬ (x ≡ 1π' 18)) (k : isInKer left x) where
    private
      abstract
        ternary : (y : fst G₈) → Period 3 G₈ y → isInKer post y
        ternary y t = let z , b = from-three y t in cong (fst post) (sym b)
          ∙ T.rec (S.squash₂ _ _) (λ c → U.Read.kills left c x per live k (fst z) (snd z)) Three.chart

    abstract
      exclude : (y : fst G₈) → Period 3 X (fst post y) → isInKer post y
      exclude y t = sym (snd (inverse 3 40 1 13 refl) X (fst post y) t) ∙ H.·IdR _
        ∙ sym (homPresℤ· post y (pos 40))
        ∙ ternary _ (sym (multiply G₈ y 3 40) ∙ short y)

private module EighteenRightProduct where
  -- For the reverse product use the same generator on S⁵.
  -- The inner composite (3E³ζ₅)α₁(19) is zero by additivity.
  -- The remaining bracket lands in π₂₃(S⁸), where the projection
  -- theorem applies to every choice of nullhomotopies.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import HigherStems.ScalarComposition using (degree)
  open import SuspensionComposition using (iterate)
  open import ThirdProjectedBracket using (W; Last)
  open import AlphaFourRise using (G₈; E²; module At)
  open import BetaOne as B using (α₁)
  import StemSeven.EtaPre as Pre
  import NineSpectrumShuffle
  import TodaIndeterminacy
  open IsGroupHom

  V = π'Gr 18 (S₊∙ 8)
  U = π'Gr 19 (S₊∙ 5)
  E³ = iterate 15 4 3
  pre = Pre.With.At.by (α₁ 14) (S₊∙ 5)
  right = compGroupHom E² pre
  exclude = (y : fst G₈) → Period 3 X (fst post y) → isInKer post y

  private
    module A = GroupStr (snd X)
    module H = GroupTheory X using (inv1g; invInv)
    Q = π'Gr 21 (S₊∙ 8)
    scale = Torsion.scale X (π'-comm 21 {A = S₊∙ 5}) 3
    abstract
      erase : (u : fst V) → pos 3 ℤ[ Q ]· S.map (_∘∙ α₁ 14) u ≡ 1π' 22
      erase = S.elim (λ _ → S.isSetPathImplicit) λ f →
        send {n = 3} (π'∘∙Hom 21 f) ∣ α₁ 14 ∣₂ (B.three 14)

      opposite : exclude → (x : fst X) (y : fst G₈) →
        x ≡ A.inv (fst post y) → Period 3 X x → x ≡ 1π' 23
      opposite h x y p t = p ∙ cong A.inv (h y
        (cong (fst scale) (sym (H.invInv _) ∙ cong A.inv (sym p)) ∙ presinv (snd scale) x
          ∙ cong A.inv t ∙ H.inv1g)) ∙ H.inv1g

  module From (z : fst W) (w : Last) (t : ∣ w ∣₂ ≡ pos 3 ℤ[ W ]· z) where
    open At w using (l; module Five)
    private
      module M = NineSpectrumShuffle.At (α₁ 0) (degree 7 3) l (α₁ 14) using (module R; module With)
      module L = TodaIndeterminacy.Spheres (α₁ 0) (degree 7 3) l using (agree)
      push = Pre.With.At.by (α₁ 13) (S₊∙ 8)
      v = fst E³ z

      abstract
        enter : (u : fst V) → S.map (_∘∙ α₁ 14) u ≡ fst push u
        enter = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (fst (π'∘∙Hom 21 f)) (sym (B.step 13))

        null : ∣ l ∘∙ α₁ 14 ∣₂ ≡ 1π' 22
        null = enter ∣ l ∣₂ ∙ cong (fst push) (cong (fst E³) t ∙ homPresℤ· E³ z (pos 3))
          ∙ homPresℤ· push v (pos 3) ∙ cong (pos 3 ℤ[ Q ]·_) (sym (enter v)) ∙ erase v

    abstract
      zero : exclude → (u : fst U) → Period 3 U u → Five.Member u → isInKer pre u
      zero h u p m = T.rec2 (S.squash₂ _ _) (λ { (a , b , e) c →
        opposite h _ (M.R.value b c) (cong (fst pre) (sym e) ∙
          M.With.shuffle a b c (isConnectedSubtr 3 3 (sphereConnected 5)))
          (send {n = 3} pre u p) })
        (transport (sym (L.agree _)) m) (Iso.fun S.PathIdTrunc₀Iso null)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import BetaOne as B using (α₁)
open import AlphaFourRise using (G₈; E²; E⁵; module At)
open import ThirdSquare using (Good; exists)
open import EighteenAlphaFour using (module Bottom)
open EighteenRightProduct using (U; pre; right; exclude)
import EighteenLeftProduct as Left
private module Right = EighteenRightProduct using (module From)
module Projection = EighteenAlphaProjection using (module From)
import FifteenThird as Three
import FifteenFifth as Five
import TernaryLine
open IsGroupHom

private
  module A = TernaryLine.At Three.G Three.comm using (module Read)
  module By (c : Good) where
    open Bottom c using (Witness)
    abstract
      projected : Witness → exclude
      projected (z , w , t , p , x , r , live , m) =
        Projection.From.exclude x r live
          (Left.From.zero z w t p _ (At.From.eight w c x m))

      reverse : Witness → (v : fst U) → Period 3 U v → isInKer pre v
      reverse u@(z , w , t , p , x , r , live , m) v per =
        cong (fst pre) (sym (cong fst (secEq (fst e) (v , per)))) ∙
        T.rec (S.squash₂ _ _) (λ ch → A.Read.kills right ch x r live
          (Right.From.zero z w t (projected u) _ (send {n = 3} E² x r) (At.From.five w c x m))
          (fst y) (snd y)) Three.chart
        where
        e : Cubical.Algebra.Group.Morphisms.GroupEquiv Three.Primary.group Five.Primary.group
        e = Five.equivalence
        y : fst Three.Primary.group
        y = invEq (fst e) (v , per)

  abstract
    next : (v : fst U) → S.map (_∘∙ α₁ 15) v ≡ fst pre v
    next = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong (fst (π'∘∙Hom 22 g)) (sym (B.step 14))

abstract
  projected : exclude
  projected y t = T.rec (S.squash₂ _ _) (λ c →
    T.rec (S.squash₂ _ _) (λ u → By.projected c u y t) (Bottom.witness c)) exists

  left-product : (y : fst G₈) → Period 3 G₈ y → isInKer post y
  left-product y t = projected y (send {n = 3} post y t)

  right-product : (v : fst U) → Period 3 U v → S.map (_∘∙ α₁ 15) v ≡ 1π' 23
  right-product v t = next v ∙ T.rec (S.squash₂ _ _) (λ c →
    T.rec (S.squash₂ _ _) (λ u → By.reverse c u v t) (Bottom.witness c)) exists

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenPrimitiveDescent where

-- The right bracket is primitive for any seventh-stem letter
-- indivisible at three on S¹⁰. Three suspensions reverse the
-- bracket. On S¹³ an ordinary target degree then takes the
-- raised letter to the normalized axis of the Moore calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open import ThreeByThree using (send; Period)

private module ElevenPrimitiveBracket where
  -- The right-hand bracket ⟨α₂(13),α₁(20),3⟩ is primitive at 3.
  -- Here α₂ is the same normalized seventh-stem axis used to
  -- construct the order-nine class. The proof uses the nonzero
  -- α₄ as an obstruction to divisibility of the earlier bracket.

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import SuspendedClasses using (pointed)
  open import HigherStems.TodaNullVariation using (module SameLeftClass)

  private module TernarySpliceSeed where
    -- An indivisible value of ⟨α₁(13),3,3E¹¹ζ₅⟩.
    -- The value is read from the marked α₄ on the three-sphere.
    -- Its divisibility would descend through all fourteen suspensions.
    open IsGroupHom
    open S using (∣_∣₂)
    import Cubical.Data.Empty as Empty
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThirdSquare using (Good; exists)
    open import BetaOne as B using (α₁)
    open import ThirdProjectedBracket using (W; Last)
    open import SuspensionComposition using (raise; iterate)
    open import EighteenAlphaFour using (module Bottom)
    open import AlphaFourRise using (module At)
    open import TernarySpliceLift using (letters; module A)
    open import TernaryEndpoints using (module Change; eight-degree)
    import AlphaFourBracket
    import FifteenThird as X
    import FifteenCubic as F
    import ThirteenMooreDetector as D
    import TernaryFourthTest as Fourth
    import StableTodaLift

    module Read = Fourth.At letters D.read using (Seed)
    private
      module By (g : Good) (w : Last) where
        module V = At w using (module From; l)
        module B₀ = StableTodaLift.Raise (α₁ 0) (degree 7 3) V.l using (even)
        u = raise 18 7 8 V.l
        module M = Change (raise 7 4 8 (α₁ 0)) (α₁ 8) (raise 7 7 8 (degree 7 3)) (degree 15 3) u u
          using (send)
        module Start = AlphaFourBracket.Output (Good.a g) w using (Member)

        abstract
          seed : Period 3 W ∣ w ∣₂ → (x : fst X.G) → Period 3 X.G x → ¬ (x ≡ 1π' 18) →
            Start.Member x → Read.Seed
          seed t x k live m = u , send {n = 3} (iterate 15 4 11) ∣ w ∣₂ t ,
            fst (iterate 17 2 10) x ,
            M.send (A.eight-step 0) (eight-degree 7) refl _
              (B₀.even 4 _ (V.From.five g x m)) ,
            D.detects (fst (iterate 17 2 10) x) (λ y e → T.rec Empty.isProp⊥ (λ { (v , p , _) →
              live (sym p ∙ X.reduced v (cong (pos 3 ℤ[ X.G ]·_) p ∙ k)) }) (F.square x y e))

      abstract
        for : (g : Good) → Bottom.Witness g → Read.Seed
        for g (z , w , t , p , x , k , live , m) = By.seed g w
          (cong (pos 3 ℤ[ W ]·_) t ∙ sym (multiply W z 3 3) ∙ p) x k live m

    abstract
      marked : T.∥ Read.Seed ∥₁
      marked = T.rec T.squash₁ (λ g → T.map (for g) (Bottom.witness g)) exists

  open IsGroupHom
  open S using (∣_∣₂)
  import Cubical.Data.Empty as Empty
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fourth-stem)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import MarkedSeventh using (seventh-stem)
  open import EighthClassification using (eighth-stem)
  open import PeriodCharts using (along; both; period)
  open import BetaOne as B using (α₁)
  open import SeventhSigns using (module First; module Last; last)
  open import MooreThirteen using (M; G; Z; inc)
  open import MooreProjection using (fourteen; three)
  import MooreUnit
  open MooreUnit.With fourteen using () renaming (period to period₁₃)
  open import ChosenCharts using (module All)
  open import TernarySpliceLift using (letters; Lifted; module By)

  import TernarySpliceKernel as K
  import TernarySpliceObstruction as O
  import TernarySpliceGroups as Groups
  import ThirteenMooreDetector as D
  import TwelfthStable
  import MooreLetters
  import RimProjection
  open S using (∣_∣₂)

  module Right (f : S₊∙ 20 →∙ S₊∙ 13) = Toda.Bracket f (α₁ 15) (degree 22 3)
  Primitive : fst G → Type₀
  Primitive x = (y : fst G) → ¬ (pos 3 ℤ[ G ]· y ≡ x)

  private
    module A = K.At letters
    module B₀ = O.At letters using (module With)
    module C = All RimProjection.complete using (eleven)
    scale = Torsion.scale Z (π'-comm 22 {A = M}) 80
    abstract
      two : (k : ℕ) (x : fst (Stem.G 8 k)) → Period 2 (Stem.G 8 k) x
      two k = along 2 (eighth-stem k) (both 2 (period 1 1) (period 1 1))

  module Given (s : First.Signs) where
    private
      module V = First.Signs s using (front; middle)
      module W = MooreLetters.At s using (module With; LiftU; b; exists; live; period)
      E = fst (Stem.step 7 4)

      abstract
        nonzero : ¬ (fst E W.b ≡ 1π' 21)
        nonzero p = W.live (sym (retEq E W.b) ∙ cong (invEq E)
          (p ∙ sym (pres1 (snd (Stem.step 7 4)))) ∙ retEq E _)

      module On (t : Last.Signs) (w : W.LiftU) where
        module R = Last.Signs t using (left; right; same)
        module U = W.With w three using (U; act; next; product; top)
        module L = A.On U.U using (module Given; Shuffle)
        module N = L.Given (Groups.seventh (seventh-stem 5)) (two 3) (fourth-stem 14) period₁₃
          using (module FromRight)
        module P = B₀.With D.test (D.period fourteen) (two 10) (Groups.triple (C.eleven 3))
          U.U (three ∣ U.U ∣₂) using (module Given)
        module Read = P.Given (Groups.eleventh (C.eleven 3))
          (fourth-stem 7) (fourth-stem 10) (fourth-stem 11) (TwelfthStable.stable 2) using (obstruct)

        abstract
          shuffle : T.∥ L.Shuffle W.b R.right ∥₁
          shuffle = T.map (λ { (v , e) → fst v , U.top v ,
            cong (fst scale) e ∙ presinv (snd scale) _
            ∙ cong (GroupStr.inv (snd Z)) (sym (homPresℤ· U.act _ (pos 80))
              ∙ cong (fst U.act) (sym R.same)) }) (U.next R.left)

          prove : (f : S₊∙ 20 →∙ S₊∙ 13) → ∣ f ∣₂ ≡ W.b →
            (x : fst G) → Right.Member f x → Primitive x
          prove f e x m y p = T.rec2 Empty.isProp⊥ (λ { seed (h , k , r , live) →
            T.rec Empty.isProp⊥ (λ q → Read.obstruct seed W.b (V.middle , V.front)
              U.product h k r live (N.FromRight.vanish W.b nonzero f
                (cong (fst (π'∘∙Hom 19 inc)) e ∙ U.product) R.right q x m y p)) shuffle })
            TernarySpliceSeed.marked (By.exists t)

    β = W.b
    abstract
      period₇ : Period 3 First.G β
      period₇ = W.period
      nonzero₇ : ¬ (β ≡ 1π' 20)
      nonzero₇ = W.live

      indivisible : (f : S₊∙ 20 →∙ S₊∙ 13) → ∣ f ∣₂ ≡ β →
        (x : fst G) → Right.Member f x → Primitive x
      indivisible f e x m y p = T.rec2 Empty.isProp⊥
        (λ t w → On.prove t w f e x m y p) last W.exists

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-degree-class)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import SuspensionComposition using (iterate; raise; module StableDegree)
open import BetaOne as B using (α₁)
open import SeventhSigns using (module First; first)
open import FifthRimGenerator using (K; module Seven)
open import RimResidueBasis using (Primitive)
open import TernaryEndpoints using (module Change)
open import TernarySpliceGroups using (module Span)
private module Upper = ElevenPrimitiveBracket using (module Given; module Right)
import TenthAlphaDescent
import StableTodaLift
open IsGroupHom
open S using (∣_∣₂)

D = π'Gr 20 (S₊∙ 10)
Right = degree 19 3
module Br (f : S₊∙ 17 →∙ S₊∙ 10) = Toda.Bracket f (α₁ 12) Right

private
  module A = Stem 7
  module U = Span (π'-comm 18 {A = S₊∙ 13}) 239 80 refl (seventh-stem 4) using (module At)
  G = π'Gr 23 (S₊∙ 13)
  module H = GroupStr (snd G)
  E = iterate 20 9 3
  triple = Torsion.scale G (π'-comm 22 {A = S₊∙ 13}) 3
  up : GroupEquiv K First.G
  up = compGroupEquiv {F = K} {G = A.G 3} {H = First.G}
    (compGroupEquiv {F = K} {G = A.G 2} {H = A.G 3} (A.step 1) (A.step 2)) (A.step 3)

  abstract
    middle : ∣ raise 19 16 3 (α₁ 12) ∣₂ ≡ ∣ α₁ 15 ∣₂
    middle = cong (fst (fst (Stem.step 3 14)))
      (cong (fst (fst (Stem.step 3 13))) (B.step 12) ∙ B.step 13) ∙ B.step 14

    last : ∣ raise 19 19 3 Right ∣₂ ≡ ∣ degree 22 3 ∣₂
    last = cong (fst (suspMapπ'Hom {A = S₊∙ 22} 21))
      (cong (fst (suspMapπ'Hom {A = S₊∙ 21} 20)) (suspended-degree-class 19 3)
        ∙ suspended-degree-class 20 3) ∙ suspended-degree-class 21 3

  module At (f : S₊∙ 17 →∙ S₊∙ 10) (live : Primitive ∣ f ∣₂) where
    h = raise 16 9 3 f
    v = pos 80 ℤ[ First.G ]· ∣ h ∣₂
    module L = StableTodaLift.Raise f (α₁ 12) Right using (odd)
    module M = Change h h (raise 19 16 3 (α₁ 12)) (α₁ 15) (raise 19 19 3 Right) (degree 22 3)
      using (send)

    abstract
      nonzero : ¬ (v ≡ 1π' 20)
      nonzero t = let x , p = Seven.divide 79 3 refl ∣ f ∣₂
                       (sym (retEq (fst up) _) ∙ cong (invEq (fst up))
                         (homPresℤ· (iterate 16 9 3) ∣ f ∣₂ (pos 80) ∙ t
                           ∙ sym (pres1 (snd up))) ∙ retEq (fst up) _)
                  in live x (sym p)

      killed : Period 3 First.G v
      killed = sym (multiply First.G ∣ h ∣₂ 3 80)
        ∙ send {n = 240} (iterate 16 9 3) _ (Seven.period ∣ f ∣₂)

      above : (x : fst D) → Br.Member f x → Upper.Right.Member h (H.inv (fst E x))
      above x m = M.send refl middle last _ (L.odd 1 x m)

    module On (s : First.Signs) where
      module P = Upper.Given s using (indivisible; period₇; β)
      a = U.At.generates v killed nonzero P.β P.period₇
      k = fst a · 80
      d = degree 12 k
      post = π'∘∙Hom 23 d

      abstract
        target : ∣ d ∘∙ h ∣₂ ≡ P.β
        target = StableDegree.scale 7 4 k h ∙ multiply First.G ∣ h ∣₂ (fst a) 80 ∙ snd a

        excludes : (x : fst D) → Br.Member f x → (y : fst D) → ¬ (pos 3 ℤ[ D ]· y ≡ x)
        excludes x m y p = P.indivisible (d ∘∙ h) target _
          (Natural.Post.member d h (α₁ 15) (degree 22 3) _ (above x m))
          (fst post (H.inv (fst E y)))
          (sym (homPresℤ· post _ (pos 3)) ∙ cong (fst post)
            (presinv (snd triple) (fst E y) ∙ cong H.inv
              (sym (homPresℤ· E y (pos 3)) ∙ cong (fst E) p)))

abstract
  exists : (f : S₊∙ 17 →∙ S₊∙ 10) → T.∥ Br.Candidate f ∥₁
  exists f = Br.from-null-classes f (TenthAlphaDescent.vanishes f)
    (source-degree 19 3 (α₁ 12) ∙ B.three 12)

  indivisible : (f : S₊∙ 17 →∙ S₊∙ 10) → Primitive ∣ f ∣₂ →
    (x : fst D) → Br.Member f x → (y : fst D) → ¬ (pos 3 ℤ[ D ]· y ≡ x)
  indivisible f t x m y p = T.rec isProp⊥ (λ s → At.On.excludes f t s x m y p) first

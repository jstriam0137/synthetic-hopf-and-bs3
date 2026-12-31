{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSeventeenAnnihilation where

-- Every class in π₂₀(S³) is killed by ν after stabilization.
-- Use a Moore basis for the binary subgroup and the exponent of
-- the full group. This controls path comparisons on π₁₉(S³).

open import Cubical.Foundations.Prelude

private module Generators where
  -- The James readout of the two Moore families, now retaining
  -- their vanishing under postcomposition by stable ν.

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)

  private module ThirdSeventeenBrackets where
    -- Brackets with initial entries of degree one and nine are killed
    -- by the stable left ν. The residual groups have stems five and
    -- thirteen, so their threefold multiples vanish.

    private module ThirdSeventeenReduction where
      -- Brackets with initial entries of degree one and nine are killed
      -- by the stable left ν. The residual groups have stems five and
      -- thirteen, so their threefold multiples vanish.

      import Cubical.HITs.SetTruncation as ST

      private module TodaOuterPeriod where
        -- Postcomposing with a null product reduces the exponent of an
        -- entire Toda bracket to that of the left indeterminacy group.
        open import Cubical.Data.Nat.Base using (ℕ; suc)
        open import Cubical.Data.Int.Base using (pos)
        import Cubical.HITs.PropositionalTruncation as T
        open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
        open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
        open import ThreeByThree using (send; Period)
        import HigherStems.TodaNaturality as Natural
        import TodaNullFirst
        open ST using (∣_∣₂)

        module After {m n : ℕ} {C D Y : Pointed₀} (a : D →∙ Y) (f : C →∙ D)
          (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
          module A = Natural.Post a f g h
          module F = TodaNullFirst.At (a ∘∙ f) g h
          post = π'∘∙Hom (suc m) a
          G = π'Gr (suc n) Y
          H = π'Gr (suc m) Y

          abstract
            bound : (r : ℕ) → ∣ a ∘∙ f ∣₂ ≡ ∣ const∙ C Y ∣₂ →
              ((x : fst G) → Period r G x) →
              (x : A.Source.Classes) → A.Source.Member x → Period r H (fst post x)
            bound r null exp x t = T.rec (ST.squash₂ _ _) (λ { (v , e) →
              cong (pos r ℤ[ H ]·_) (sym e) ∙ send {n = r} F.pre v (exp v) })
              (F.factors null _ (A.member x t))

      open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
      open import SuspensionComposition using (iterate; raise; module Post)
      open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
      open import Cubical.Homotopy.Loopspace using (Ω)
      open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap)
      open import ThreeByThree using (Period)
      open import HigherStems.ScalarComposition using (degree)
      open import StemSeven.Cyclic120 using (module Chart)
      import ThirdSeventeenAction as A
      import StableTodaLift
      import TodaRaise

      import HigherStems.Toda as Toda
      module At (v : S₊∙ 25 →∙ S₊∙ 22) (twice : (x : fst A.Y) → Period 2 A.Y x)
        {n : ℕ} (f : S₊∙ (suc n) →∙ Ω (S₊∙ 3)) (g : S₊∙ 18 →∙ S₊∙ (suc n)) where
        open A.At v using (product)
        open A.At.With v twice using (detects)
        module B = Toda.Bracket f (degree n 2) g
        private
          a = botᵣ {A = S₊∙ 2} (suc n) f
          b = degree (suc n) 2
          c = suspMap 17 g
          module R = TodaRaise.Loops (S₊∙ 2) 2 f g
          module L = StableTodaLift.Raise a b c
          module D = TodaOuterPeriod.After v (raise (suc n) 2 22 a)
            (raise (suc n) (suc n) 22 b) (raise 18 (suc n) 22 c)

        abstract
          test : isContr (π' (suc (suc (22 + n))) (S₊∙ 22)) →
            ((x : fst D.G) → Period 3 D.G x) →
            (x : B.Classes) → B.Member x → isInKer product (ST.map (botᵣ {A = S₊∙ 2} 19) x)
          test zero three x m = detects (ST.map (botᵣ {A = S₊∙ 2} 19) x)
            (D.bound 3 (isContr→isProp zero _ _) three _
              (L.even 11 _ (R.send x m)))

    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import LowProducts using (ν; η)
    open import SuspensionComposition using (iterate; raise; module Post)
    open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap)
    open import StableStems.Vanishing using (fourth-stem; fifth-stem)
    open import ThreeByThree using (Period)
    open import HigherStems.ScalarComposition using (degree)
    open import StemSeven.Cyclic120 using (module Chart)
    open import ThirdSeventeenProduct using (product; twice)

    import TwelfthStable
    import ThirteenComplete
    import ThirdJamesMark as James

    module At = ThirdSeventeenReduction.At (ν 17) twice

    module First (f : S₊∙ 3 →∙ Ω (S₊∙ 3)) (g : S₊∙ 18 →∙ S₊∙ 3) where
      open At f g
      killed : (x : B.Classes) → B.Member x → isInKer product (fst (James.L.Source.up 18) x)
      killed = test (fourth-stem 16) (λ u → isContr→isProp (fifth-stem 15) _ _)

    module Second (f : S₊∙ 11 →∙ Ω (S₊∙ 3)) (g : S₊∙ 18 →∙ S₊∙ 11) where
      open At f g
      killed : (x : B.Classes) → B.Member x → isInKer product (fst (James.L.Source.up 18) x)
      killed = test (TwelfthStable.stable 8) (Chart.period 2 _ (ThirteenComplete.stable 7))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import ThreeByThree using (send; Period)
  open import Cubical.Data.Sigma using (_×_)
  import MooreBracketPeriod
  open import SeventeenSuspension using (G)
  open import UnstableClient using (twelve-five)
  open import ThirdJamesMark using (module L)
  open import JamesTest using (James; Agreement)
  open import MuClassification using (Candidate; module Candidate; james-value; exists)
  open import FifteenFifthBracket using (Witness; lifted)
  import CyclicInvolutionMatch
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import NinthStemCandidate as N
  import FifthBracketInput
  import FifthInvolution as V
  import NineGeometric as Geo
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThirdSeventeenProduct using (product)
  open import FifteenFifthInclusion using (a; E²) renaming (x to x₃)
  open import SeventeenFirstMarked using (module Left; q)
  import FifteenThirdBinary as Previous
  import MooreJamesThird as Moore
  import TodaSelection
  open S using (∣_∣₂)

  private
    U = π'Gr 10 (Ω (S₊∙ 3))
    d = degree 10 2
    abstract
      involution : Geo.target ≡ V.u
      involution = CyclicInvolutionMatch.At.unique 29 twelve-five 15 refl _ V.u
        Geo.twice V.order Geo.nonzero V.nonzero

  module At (h : James) (p : Agreement h) where
    H = L.H h 18
    First = T.∥ Σ[ y ∈ fst G ] (fst H y ≡ a) ×
      (pos 2 ℤ[ G ]· y ≡ fst q a) × isInKer product y ∥₁
    Second = T.∥ Σ[ w ∈ Witness ] Σ[ y ∈ fst G ] (fst H y ≡ fst w) × Period 2 G y × isInKer product y ∥₁
    private
      module R (g : S₊∙ 18 →∙ S₊∙ 3) (e : ∣ g ∣₂ ≡ x₃) where
        module A = Left.At g
        module D = Moore.Suspension 17
        open Left using (left; c; d)
        abstract
          right : T.∥ A.C.Bracket.RightNull ∥₁
          right = Iso.fun S.PathIdTrunc₀Iso (D.injective _ (sym (TodaSelection.Degree.Action.post 17 2 2 g)
            ∙ send {n = 2} D.E ∣ g ∣₂ (cong (pos 2 ℤ[ π'Gr 17 (S₊∙ 3) ]·_) e
              ∙ snd (fst (fst Previous.chart) fone))))

        module Read (r : A.C.Bracket.RightNull) where
          v = A.C.coextension r
          z = ∣ A.f ∘∙ v ∣₂
          module M = Moore.On.Evaluate h p A.f (cong ∣_∣₂ A.bottom) 17 g v (A.top r)
          abstract
            killed : isInKer product (fst (L.Source.up 18) z)
            killed = ThirdSeventeenBrackets.First.killed c g z T.∣ (left , r) , sym (cong ∣_∣₂ (A.C.factorization left r)) ∣₁

        obtain : First
        obtain = T.map (λ r → fst (L.Source.up 18) (Read.z r) ,
          Read.M.hopf r ∙ cong (fst E²) e ,
          Read.M.twice r ∙ cong (fst q) (cong (fst E²) e) , Read.killed r) right

      module With (c : Candidate) where
        f = botᵣ⁻ {A = S₊∙ 2} 11 (Candidate.μ₃ c)
        g = h ∘∙ f
        module P = Natural.Post h f d N.right-base
        module B = Toda.Bracket f d N.right-base
        module Order = MooreBracketPeriod.On (S₊∙ 3) f N.right-base

        abstract
          image : ∣ g ∣₂ ≡ fst (L.Target.down 10) V.u
          image = sym (Iso.ret (fst (L.Target.adj 10)) ∣ g ∣₂)
            ∙ cong (fst (L.Target.down 10)) (james-value h p c ∙ involution)

          possible : T.∥ B.Candidate ∥₁
          possible = B.from-null-classes (source-degree 10 2 f ∙ send {n = 2}
            (L.Source.down 10) ∣ Candidate.μ₃ c ∣₂ (Candidate.twice c)) FifthBracketInput.right

          hit : Second
          hit = T.map (λ { (x , m) → lifted g image (P.class-map x) (P.member x m) ,
            fst (L.Source.up 18) x , cong (fst (L.Target.up 18))
              (cong (fst (π'∘∙Hom 18 h)) (Iso.ret (fst (L.Source.adj 18)) x)) ,
            send {n = 2} (L.Source.up 18) x (Order.period FifthBracketInput.test x m) ,
            ThirdSeventeenBrackets.Second.killed f N.right-base x m }) possible

      get : (u : fst (π'Gr 17 (S₊∙ 3))) → u ≡ x₃ → First
      get = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) R.obtain

    abstract
      first : First
      first = get x₃ refl

      hit : Second
      hit = T.rec T.squash₁ With.hit exists

open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import JamesTest using (James; Agreement)
open import SeventeenSuspension using (G)
open import SeventeenJamesKernel using (axes; basis)
open import SeventeenThirdIntegral using (exponent)
open import SeventeenThirdBinary using (module Bit)
open import ThirdSeventeenProduct using (product; X; odd; eta)
open import FifteenFifthInclusion using (a)
open import SeventeenFirstMarked using (q)
open import FifteenFifthBracket using (Witness)
open import ThreeByThree using (Period)
open import SplitKernel using (e₂)
import SeventeenThirdBinary as S
import SeventeenLowMarked
import ReflectingJamesReadout as James

private
  module A = GroupStr (snd X)
  module B = SeventeenLowMarked.Coordinates.Triple 3 1 1

  module At (h : James) (p : Agreement h) where
    module V = Generators.At h p

    module Given (w : Witness) (y z : fst G) (r : fst V.H y ≡ a) (s : fst V.H z ≡ fst w)
      (t : pos 2 ℤ[ G ]· y ≡ fst q a) (u : Period 2 G z)
      (ky : isInKer product y) (kz : isInKer product z) where
      module L = S.On.Basis.Chart h p w y z r s t u
      e = fst L.chart
      f : GroupHom B.P X
      fst f i = fst product (fst (fst e i))
      snd f = makeIsGroupHom λ i j →
        cong (fst product) (cong fst (IsGroupHom.pres· (snd L.chart) i j))
        ∙ IsGroupHom.pres· (snd product) _ _
      trivial : GroupHom B.P X
      trivial = (λ _ → A.1g) , makeIsGroupHom λ _ _ → sym (A.·IdR _)
      abstract
        all : (x : fst Bit.group) → isInKer product (fst x)
        all x = cong (fst product) (cong fst (sym (secEq e x)))
          ∙ B.agree f trivial (cong (fst product) L.first-axis ∙ ky)
            (cong (fst product) L.second-axis ∙ kz)
            (cong (fst product) L.last-axis ∙ eta (fst basis e₂)) (invEq e x)

    abstract
      binary : (x : fst Bit.group) → isInKer product (fst x)
      binary x = T.rec2 (ST.squash₂ _ _) (λ { (y , r , t , ky) (w , z , s , u , kz) →
        Given.all w y z r s t u ky kz x }) V.first V.hit

abstract
  vanish : (x : fst G) → isInKer product x
  vanish x = sym (odd x) ∙ T.rec (ST.squash₂ _ _) (λ p → At.binary James.james p
    (pos 3 ℤ[ G ]· x , sym (multiply G x 4 3) ∙ exponent x)) James.comparison

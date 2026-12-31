{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySixthCoordinate where

-- Normalize the sixth observation and preserve the precise class
-- on γ, not just its orientation after doubling.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)

private module ThreeCellCoordinate where
  -- Normalize observation six without changing the map in X₂ or
  -- the two observations used to specify its lift.

  private module ThreeCellSwitch where
    -- Change of lift with only observation six affected.

    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

    private module ThreeCellColumn where
      -- Put the suspension of the bottom class in the seventh coordinate
      -- of layer two. Rows five, six and seven read zero, Sq¹ and Sq³,
      -- respectively. The last vanishes by Sq² x = 0.
      open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
      open import Cubical.Data.Nat using (ℕ; _+_)
      open import Cubical.Data.Nat.Order using (_<_; <-+ˡ; ≤-refl)
      open import Cubical.Data.List.Base using ([]; _∷_)
      open import Cubical.HITs.Susp using (Susp∙)
      open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
      open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
      open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
      open import HopfInvariantOne.Geometry.SteenrodConnecting using
        (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; SqRed⁺-standard-suspension)
      open import SteenrodChains using (shift; Chain; _#_)
      open import StableProfiles using (P2; R3)
      open import AdamsTerms using (H; module At)
      open import FreeSteenrodLayer using (module Layer)
      import RestrictRow
      import SqThreeFromTwo
      open ST using (∣_∣₂)
      open IsGroupHom using (pres1; pres·)

      module E = Layer P2 43
        using (module C; Idx; L; coordinates; expression; factors; fundamental; reads; term)
      module U = LES.Suspension ℤ/2
      private
        module R = At.R E.L using (faithful; square)
        module Row (u : ℕ) = RestrictRow.AtLayer P2 42 u
        tail : Chain → Chain
        tail [] = []
        tail (a ∷ l) = l

        abstract
          one : E.term 18 (7 # (1 ∷ [])) ≡ SqRed⁺ 61 1 (E.fundamental 7)
          one = R.faithful 62 _ _ (E.C.actual 18 (7 # (1 ∷ [])) refl
            ∙ sym (R.square 61 1 (E.fundamental 7)))

          two : E.term 20 (8 # (2 ∷ [])) ≡ SqRed⁺ 62 2 (E.fundamental 8)
          two = R.faithful 64 _ _ (E.C.actual 20 (8 # (2 ∷ [])) refl
            ∙ sym (R.square 62 2 (E.fundamental 8)))

          three : E.term 20 (7 # (3 ∷ [])) ≡ SqRed⁺ 61 3 (E.fundamental 7)
          three = R.faithful 64 _ _ (E.C.actual 20 (7 # (3 ∷ [])) refl
            ∙ sym (R.square 61 3 (E.fundamental 7)))

      module On (D : Pointed₀) (small : (i : ℕ) → 2 + i < 60 → (a : fst (H D (2 + i))) → a ≡ 0ₕ∙ _)
          (x : fst (H D 60)) (null₂ : SqRed⁺ 60 2 x ≡ 0ₕ∙ 62) where
        S = Susp∙ (typ D)
        private
          abstract
            low : (i : ℕ) → shift P2 i < 17 → (a : fst (H S (44 + shift P2 i))) → a ≡ 0ₕ∙ _
            low i bound a = sym (W.up-down {A = D} a)
              ∙ cong (fst (W.up {A = D})) (small (41 + shift P2 i) (<-+ˡ {k = 43} bound)
                (fst (W.down {A = D}) a))
              ∙ pres1 (snd (W.up {A = D}))
              where module W = U (43 + shift P2 i)

        module With (a : S →∙ E.factors (7 , tt)) (e : ∣ a ∣₂ ≡ fst (U.up 60 {A = D}) x) where
          private
            axis : (i : E.Idx) → S →∙ E.factors i
            axis (7 , _) = a
            axis _ = const∙ _ _

          v : S →∙ E.L
          v = evaluation {L = E.coordinates} axis

          private
            module A = AbGroupStr (snd (H S 64))
            r = coHomFun∙ {G = ℤ/2} 64 v
            abstract
              each : coHomFun∙ 61 v (E.fundamental 7) ≡ fst (U.up 60 {A = D}) x
              each = cong (coHomFun∙ 61 v) (E.reads (7 , tt))
                ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 61) refl) ∙ e

              off : coHomFun∙ 62 v (E.fundamental 8) ≡ 0ₕ∙ 62
              off = cong (coHomFun∙ 62 v) (E.reads (8 , tt))
                ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 62) refl)

              leading : r (E.term 20 (8 # (2 ∷ []))) ≡ A.0g
              leading = cong r two ∙ SqRed⁺-natural 62 2 v (E.fundamental 8)
                ∙ cong (SqRed⁺ 62 2) off ∙ pres1 (snd (SqRed⁺Hom {A = S} 62 2))

              rest : r (E.expression 20 (tail (R3 7))) ≡ A.0g
              rest = Row.On.leading 20 17 (3 , refl) {S} low v (7 # (3 ∷ [])) (tail (tail (R3 7))) tt
                ∙ cong r three ∙ SqRed⁺-natural 61 3 v (E.fundamental 7)
                ∙ cong (SqRed⁺ 61 3) each ∙ SqRed⁺-standard-suspension {A = D} 60 3 x
                ∙ cong (fst (U.up 63 {A = D})) (SqThreeFromTwo.third 60 x null₂)
                ∙ pres1 (snd (U.up 63 {A = D}))

          abstract
            five : coHomFun∙ 61 v (E.expression 17 (R3 5)) ≡ 0ₕ∙ 61
            five = Row.On.vanishes 17 17 ≤-refl {S} low v (R3 5) tt

            six : coHomFun∙ 62 v (E.expression 18 (R3 6)) ≡ fst (U.up 61 {A = D}) (SqRed⁺ 60 1 x)
            six = Row.On.leading 18 17 (1 , refl) {S} low v (7 # (1 ∷ [])) (tail (R3 6)) tt
              ∙ cong (coHomFun∙ 62 v) one ∙ SqRed⁺-natural 61 1 v (E.fundamental 7)
              ∙ cong (SqRed⁺ 61 1) each ∙ SqRed⁺-standard-suspension {A = D} 60 1 x

            seven : coHomFun∙ 64 v (E.expression 20 (R3 7)) ≡ 0ₕ∙ 64
            seven = pres· (snd (coHomHom∙ {G = ℤ/2} 64 v)) (E.term 20 (8 # (2 ∷ [])))
              (E.expression 20 (tail (R3 7))) ∙ cong₂ A._+_ leading rest ∙ A.+IdL _

    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Data.Nat.Order using (_<_)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import StableProfiles using (R3)
    open ST using (∣_∣₂)
    open IsGroupHom using (pres1)

    import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Cell
    open ThreeCellColumn using (module E; module U)

    import SimultaneousTransgression as Trans

    module On {X : Pointed₀} (q : X →∙ E.L) where
      Y = fiber∙ q
      p : Y →∙ X
      p = fst , refl
      private module L = Cell.Evaluation q using (evaluation)

      Incident : (n : ℕ) → coHomRed n ℤ/2 Y → coHomRed (suc n) ℤ/2 E.L → Type₀
      Incident n b db = coHomFun∙ (suc n) L.evaluation db ≡ fst (LES.Sequence.connecting p ℤ/2 n) b

      module At (b₅ : coHomRed 60 ℤ/2 Y) (b₆ : coHomRed 61 ℤ/2 Y) (b₇ : coHomRed 63 ℤ/2 Y)
        (i₅ : Incident 60 b₅ (E.expression 17 (R3 5)))
        (i₆ : Incident 61 b₆ (E.expression 18 (R3 6)))
        (i₇ : Incident 63 b₇ (E.expression 20 (R3 7)))
        (D : Pointed₀) (small : (i : ℕ) → 2 + i < 60 → (a : coHomRed (2 + i) ℤ/2 D) → a ≡ 0ₕ∙ _)
        (x : coHomRed 60 ℤ/2 D) (null₂ : SqRed⁺ 60 2 x ≡ 0ₕ∙ 62) where
        module A = ThreeCellColumn.On D small x null₂
        Result = Σ[ w ∈ (D →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) × (coHomFun∙ 60 w b₅ ≡ 0ₕ∙ 60)
          × (coHomFun∙ 61 w b₆ ≡ SqRed⁺ 60 1 x) × (coHomFun∙ 63 w b₇ ≡ 0ₕ∙ 63)

        private
          module With (a : A.S →∙ E.factors (7 , tt)) (e : ∣ a ∣₂ ≡ fst (U.up 60 {A = D}) x) where
            module C = A.With a e
            module B (n : ℕ) = Trans.Along.At q D n C.v
            w = B.w 60

            abstract
              five : coHomFun∙ 60 w b₅ ≡ 0ₕ∙ 60
              five = U.up-injective 60 {A = D} (sym (B.pull 60 b₅ _ i₅)
                ∙ C.five ∙ sym (pres1 (snd (U.up 60 {A = D}))))

              six : coHomFun∙ 61 w b₆ ≡ SqRed⁺ 60 1 x
              six = U.up-injective 61 {A = D} (sym (B.pull 61 b₆ _ i₆) ∙ C.six)

              seven : coHomFun∙ 63 w b₇ ≡ 0ₕ∙ 63
              seven = U.up-injective 63 {A = D} (sym (B.pull 63 b₇ _ i₇)
                ∙ C.seven ∙ sym (pres1 (snd (U.up 63 {A = D}))))

            result : Result
            result = w , B.projection 60 , five , six , seven

        abstract
          exists : T.∥ Result ∥₁
          exists = T.map (λ { (a , e) → With.result a e }) (ST.elim
              {B = λ z → T.∥ Σ[ a ∈ (A.S →∙ E.factors (7 , tt)) ] ∣ a ∣₂ ≡ z ∥₁}
              (λ _ → isProp→isSet T.squash₁) (λ a → T.∣ a , refl ∣₁) (fst (U.up 60 {A = D}) x))

  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import StableTower using (T₁₂; x₂; x₃)
  open import ThreeCellNormalized using (D; x; null₂)
  open import ThreeCellLines using (module U)

  import ThreeCellAdjustment
  import StableTimeline

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (o₃; X₂; X₃; module B₂; t₂; t₃; module R₃′)
    private
      c₂ : isConnected 45 (typ X₂)
      c₂ = fst (fst (snd (snd (x₂ t₂))))

      c₃ : isConnected 44 (typ X₃)
      c₃ = fst (fst (snd (snd (x₃ t₃))))

      module W = ThreeCellSwitch.On.At B₂.S.q
        ∣ o₃ (5 , tt) ∣₂ ∣ o₃ (6 , tt) ∣₂ ∣ o₃ (7 , tt) ∣₂
        (R₃′.incidence (snd t₃) (5 , tt))
        (R₃′.incidence (snd t₃) (6 , tt))
        (R₃′.incidence (snd t₃) (7 , tt))
        D U.small ∣ x ∣₂ (cong ∣_∣₂ null₂) using (exists)

    module M = ThreeCellAdjustment.On B₂.S.projection
      (isConnectedSubtr 40 5 c₂) (isConnectedSubtr 40 4 c₃)
      ∣ o₃ (5 , tt) ∣₂ ∣ o₃ (6 , tt) ∣₂ ∣ o₃ (7 , tt) ∣₂ using (module At; Switch)

    abstract
      switch : T.∥ M.Switch ∥₁
      switch = W.exists

      adjust : (b : D →∙ X₃) → T.∥ M.At.Result b ∥₁
      adjust b = M.At.adjust b switch

open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import StableTower using (T₁₂)
open import DyadicPowers using (dyadic)
open import KappaNuSquare using (X)
open import TwentyChosenGamma using (D; bottom; γ)
import StableTimeline

import TwentyMarkedGamma
import TwentyRelativeInputs
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (o₃; X₃; module B₀; module B₁; module B₂)
  open TwentyMarkedGamma.Over t using (value; down; Oriented; Mark)
  open TwentyRelativeInputs.Over t false public using (Good)
  private
    module A = ThreeCellCoordinate.Over t using (module M; adjust)
    module O = TwentyMarkedGamma.Over t using (normalized)

    associate : (v : D →∙ X₃) → down ∘∙ v ≡
      B₀.S.projection ∘∙ (B₁.S.projection ∘∙ (B₂.S.projection ∘∙ v))
    associate v = ∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) v
       ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection v)

    module At (b : Oriented) (z : A.M.At.Result (fst b)) where
      v = fst b
      h = fst z
      p = fst (snd z)
      a = fst (snd (snd z))
      k = fst (snd (snd (snd z)))
      r = snd (snd (snd (snd z)))
      u = o₃ (5 , tt)

      abstract
        same : ∣ down ∘∙ h ∣₂ ≡ ∣ down ∘∙ v ∣₂
        same = cong ∣_∣₂ (associate h)
          ∙ cong (ST.map (λ g → B₀.S.projection ∘∙ (B₁.S.projection ∘∙ g))) p
          ∙ cong ∣_∣₂ (sym (associate v))

        image : value h ≡ value v
        image = cong (ST.rec ST.squash₂ (λ g → fst (π'∘∙Hom 65 g) γ)) same

        restrict : ∣ u ∘∙ (v ∘∙ bottom) ∣₂ ≡ ∣ u ∘∙ (h ∘∙ bottom) ∣₂
        restrict = cong ∣_∣₂ (sym (∘∙-assoc u v bottom))
          ∙ cong (ST.map (_∘∙ bottom)) (sym a) ∙ cong ∣_∣₂ (∘∙-assoc u h bottom)

        mark : Mark h
        mark = (λ e → fst (fst (snd b)) (restrict ∙ e)) , (r ∙ snd (fst (snd b)))

      result : Oriented
      result = h , mark , (cong (dyadic X 1) image ∙ snd (snd b))

      fixed : Good result
      fixed = k

  Normal = Σ[ b ∈ Oriented ] Good b

  abstract
    adjust : (b : Oriented) → T.∥ Σ[ b′ ∈ Oriented ] Good b′ × (value (fst b′) ≡ value (fst b)) ∥₁
    adjust b = T.map (λ z → At.result b z , At.fixed b z , At.image b z) (A.adjust (fst b))

    normalized : T.∥ Normal ∥₁
    normalized = T.rec T.squash₁ (λ b → T.map (λ { (v , e , _) → v , e }) (adjust b))
      O.normalized

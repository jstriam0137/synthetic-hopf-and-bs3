{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenCubic where

-- The seventeenth stable stem has no 3-primary torsion.
-- The proof starts with divisibility of the full group π₂₂(S⁵).

open import Cubical.Foundations.Prelude

private module SeventeenFourth where
  -- In the quaternionic decomposition the first factor is read by
  -- Σq. The order-two fold on S⁵ extends 2Σq over J₂(S⁸). Since
  -- E² has binary image on π₂₁(S⁷), this also bounds the image of
  -- Σq on the single suspension. The other factor is handled by E²
  -- on π₂₀(S³).

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import Cubical.HITs.SetTruncation as S

  private module JamesTargetPower where
    -- A multiplication with axis degrees (1,k) on the target extends
    -- k times any suspended map over the second James stage. Consequently
    -- composites with its suspension kernel have a controlled exponent.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
    open import Cubical.Data.Nat.Order using (_≤_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Wedge using (fold⋁)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
    open import CellObstruction using (Null; free; pointed; Extend; attach)
    open import ThreeByThree using (Period)
    import StemSeven.EtaPre as Pre
    import StemSeven.JamesStage as Stage
    import WhiteheadMultiple as Product
    open S using (∣_∣₂)

    module Over (b k : ℕ) where
      Y = S₊∙ (2 + b)
      module P₀ = Product.Over b b using (module Multiple)
      module M = P₀.Multiple k using (module For; module L; e)
      module L = M.For {F = Y} (fold⋁ , refl)
      d = M.e

      private
        abstract
          connected : isConnected 3 (typ Y)
          connected = isConnectedSubtr' b 3 (sphereConnected (2 + b))

      module At (a : ℕ) (f : S₊∙ (2 + a) →∙ Y) (small : L.Small) where
        module A = Stage.At a
        module U = Product.Over a a using (W; attach; attach-null; prod; toProd)
        X = A.X
        v = d ∘∙ f

        private
          fold : typ U.W → typ Y
          fold = fst v ∘ fold⋁

          abstract
            extend : T.∥ Σ[ g ∈ (typ X × typ X → typ Y) ] g ∘ U.prod ≡ fold ∥₁
            extend = T.rec T.squash₁ (λ { (w , l , r) → run w l r }) (L.extend small)
              where
              run : (w : typ Y → typ Y → typ Y) → ((y : typ Y) → w y (pt Y) ≡ y) →
                ((y : typ Y) → w (pt Y) y ≡ fst d y) →
                T.∥ Σ[ g ∈ (typ X × typ X → typ Y) ] g ∘ U.prod ≡ fold ∥₁
              run w l r = Tr.rec {n = 1} T.squash₁ (λ p → T.∣ g , funExt (λ
                { (P.inl x) → left x
                ; (P.inr x) → right x
                ; (P.push tt i) → p i }) ∣₁)
                (fst (isConnectedPathP 1 {A = λ i → g (U.prod (P.push tt i)) ≡ fold (P.push tt i)}
                  (isConnectedPath 2 connected _ _) (left (pt X)) (right (pt X))))
                where
                g : typ X × typ X → typ Y
                g (x , y) = w (fst v x) (fst f y)
                left : (x : typ X) → g (U.prod (P.inl x)) ≡ fold (P.inl x)
                left x = cong (w (fst v x)) (snd f) ∙ l (fst v x)
                right : (x : typ X) → g (U.prod (P.inr x)) ≡ fold (P.inr x)
                right x = cong (λ z → w z (fst f x)) (snd v) ∙ r (fst f x)

            square : Null (fold ∘ U.attach)
            square = T.map (λ { (g , p) → g (U.toProd (P.inr tt)) ,
              funExt λ z → sym (funExt⁻ p (U.attach z)) ∙ cong g (U.attach-null z) }) extend

            move : Extend (fold⋁ ∘ A.J₂.W) (fst v)
            move = attach (fold⋁ ∘ A.J₂.W) (fst v) square

        module InDegree (n : ℕ) (range : suc n + 2 ≤ 3 · (2 + a)) where
          E = suspMapπ'Hom {A = X} n
          post = π'∘∙Hom n v
          module J₂ = A.InDegree n

          private
            e = J₂.equiv range
            abstract
              first : (x : fst (π'Gr n X)) → isInKer E x → isInKer (A.Q.A→B n) x
              first x t = sym (retEq (fst e) _) ∙ cong (invEq (fst e))
                (J₂.realize-bottom x ∙ t ∙ sym (IsGroupHom.pres1 (snd e))) ∙ retEq (fst e) _

          abstract
            kernel : (x : fst (π'Gr n X)) → isInKer E x → isInKer post x
            kernel = S.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → S.squash₂ _ _ _ _)) λ w t →
              pointed (v ∘∙ w) (T.map2 (λ { (g , u) (z , p) → g z , funExt λ x →
                sym (u (fst w x)) ∙ cong g (funExt⁻ p x) }) move (free (A.bottom ∘∙ w) (first ∣ w ∣₂ t)))

      module From (a : ℕ) (f : S₊∙ (suc a) →∙ S₊∙ (suc b)) (small : L.Small)
        (n : ℕ) (range : 2 + n + 2 ≤ 3 · (2 + a)) where
        module U = At a (suspMap a f) small using (module InDegree)
        module B = U.InDegree (suc n) range
        G = π'Gr (suc n) Y
        post = π'∘∙Hom (suc n) (suspMap a f)
        E₁ = suspMapπ'Hom {A = S₊∙ (suc a)} n
        E₂ = B.E

        private
          abstract
            action : (w : S₊∙ (suc n) →∙ S₊∙ (suc a)) →
              fst B.post (fst E₁ ∣ w ∣₂) ≡ pos k ℤ[ G ]· fst post (fst E₁ ∣ w ∣₂)
            action w = cong ∣_∣₂ (∘∙-assoc d (suspMap a f) (suspMap n w)
              ∙ cong (d ∘∙_) (sym step))
              ∙ cong (fst pre) M.L.suspended ∙ homPresℤ· pre ∣ idfun∙ Y ∣₂ (pos k)
              ∙ cong (pos k ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idʳ _ ∙ step))
              where
              step : suspMap n (f ∘∙ w) ≡ suspMap a f ∘∙ suspMap n w
              step = suspend-composite-at a n f w
              pre : GroupHom (π'Gr (suc b) Y) G
              pre = Pre.With.At.by (f ∘∙ w) Y

        abstract
          kills : (x : fst (π'Gr n (S₊∙ (suc a)))) → isInKer E₂ (fst E₁ x) →
            Period k G (fst post (fst E₁ x))
          kills x t = sym (S.elim {B = λ z → fst B.post (fst E₁ z) ≡ pos k ℤ[ G ]· fst post (fst E₁ z)} (λ _ → S.isSetPathImplicit) action x) ∙ B.kernel (fst E₁ x) t

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import ChosenCharts using (_⊕_)
  open import RelativeMultiple using (Killed)
  import SeventeenSuspension as Low
  open import SeventeenFifthImage using (Initial)

  open Low using (module D; H)
  open IsGroupHom

  A = π'Gr 20 (S₊∙ 7)
  U = π'Gr 20 (S₊∙ 4)
  module V = GroupStr (snd U)
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 20
  E₈ = suspMapπ'Hom {A = S₊∙ 8} 21
  E = compGroupHom E₇ E₈

  module O = JamesTargetPower.Over 3 2 using (module From)

  module At (q : S₊∙ 7 →∙ S₊∙ 4) (e : GroupEquiv (A ⊕ Low.G) U)
    (coordinate : (x : fst A) (y : fst Low.G) →
      fst (fst e) (x , y) ≡ fst (π'∘∙Hom 20 q) x V.· fst Low.E₃ y)
    (bound : Killed 64 (π'Gr 22 (S₊∙ 9)))
    (small : Killed 2 (π'Gr 8 (S₊∙ 5)))
    (divide : (y : fst Low.G) → Low.D.Has (fst Low.E² y)) where
    private
      module Tgt = O.From 6 q (small _) 20 (0 , refl) using (kills; post)
      h = compGroupHom E₇ Tgt.post

      abstract
        post : (x : fst A) → fst Low.E₄ (fst (π'∘∙Hom 20 q) x) ≡ fst h x
        post = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (suspend-composite-at 6 20 q g)

        -- Only the bound on E² is needed. The suspended Hopf map
        -- still controls the entire image before double suspension.
        binary : (x : fst A) → pos 2 ℤ[ H ]· (pos 64 ℤ[ H ]· fst h x) ≡ 1π' 22
        binary x = cong (pos 2 ℤ[ H ]·_) (sym (homPresℤ· h x (pos 64)))
          ∙ Tgt.kills _ (homPresℤ· E x (pos 64) ∙ bound _)

        top : (x : fst A) → D.Has (fst Low.E₄ (fst (π'∘∙Hom 20 q) x))
        top x = subst D.Has (sym (post x)) (D.drop 64 1 21 refl _ (D.drop 2 2 1 refl _
          T.∣ 1π' 22 , pres1 (snd D.P) ∙ sym (binary x) ∣₁))

    abstract
      initial : Initial
      initial u = subst D.Has (sym (pres· (snd Low.E₄) (fst (π'∘∙Hom 20 q) x) (fst Low.E₃ y))
        ∙ cong (fst Low.E₄) (sym (coordinate x y) ∙ secEq (fst e) u)) (D.combine _ _ (top x) (divide y))
        where
        x : fst A
        x = fst (invEq (fst e) u)
        y : fst Low.G
        y = snd (invEq (fst e) u)

open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StableStems.Range using (module Stem)
open import StemSeven.FourthStem using (q)
open import UnstableClient using (quaternionic)
open import RelativeMultiple using (Divisible; Killed)
open import PrimaryVanishing using (Free; module At)
open import PeriodCharts using (along; both; period)
open import ChosenCharts using (C; K; module All)
open import RimProjection using (complete)
open import UnstableClient using (nine-five)
open import StemSeven.Cyclic120 using (module Chart)
import RimLocalizedKernel as Axes
import RimBound19
import SixteenLowCharts
import FourteenFifthBounds
import SeventeenRimPassage as Rim
import SeventeenThird as Three
module Four = SeventeenFourth
import SeventeenFifthImage as Five
import SeventeenCubicRise as Rise
import SeventeenGenerated

module R = Stem 17
private
  module A = All complete using (nine)
  module J₂ = Rim.At SixteenLowCharts.twenty-four Axes.hits RimBound19.killed
  module Q = Four.At q (quaternionic 19) (λ _ _ → refl) FourteenFifthBounds.nine (Chart.period 1 _ nine-five) Three.divide
  abstract
    two : Killed 2 (π'Gr 21 (S₊∙ 13))
    two = along 2 (A.nine 2) (both {C 2} {K} 2 (period 1 1)
      (both 2 (period 1 1) (period 1 1)))

abstract
  five : Divisible 3 Five.G
  five = Five.At.divide two J₂.free Axes.divide Q.initial

  fifth-image : Five.Test
  fifth-image = Five.D.along Five.E² five

module Division = Rise.From fifth-image
open Division public using (seven; nine; eleven; thirteen; fifteen; seventeen; nineteen)

abstract
  vanishes : Free 3 (R.G 0)
  vanishes = Division.free SeventeenGenerated.generated

  stable : (k : ℕ) → Free 3 (R.G k)
  stable = Division.stable SeventeenGenerated.generated

  power : (n k : ℕ) → Free (3 ^ n) (R.G k)
  power n k = At.powers 3 (stable k) n

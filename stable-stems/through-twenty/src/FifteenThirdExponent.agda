{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThirdExponent where

-- The circle model has incidences 2 through 9. Reduced torsion at
-- 2, 3 and 5, and cancellation at 7, give an integral exponent of 30.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)

private module CircleIncidencePowers where
  -- Propagate a target exponent through a tower of incidence pairs.
  -- The products of all incidences are never expanded. Each individual
  -- factor only needs to act injectively on the multiples in question.
  open import Cubical.Foundations.Univalence using (ua)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.Pushout as P
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThreeByThree using (Period)
  open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
  open import StemSeven.SphereAction using (scale)
  open import StemSeven.PairCollapse using (pair; inc; collapse)
  open import MooreUnitLayers using (DegreeOf)
  open import MooreLoopPower using (module On; Kills; module Layer; zero)

  Cancels : Group₀ → ℕ → ℕ → Type₀
  Cancels A m d = (x : fst A) → Period m A (pos d ℤ[ A ]· x) → Period m A x

  module In (A : Group₀) (m : ℕ) where
    private module A = GroupStr (snd A)
    abstract
      combine : (a b : ℕ) → Cancels A m a → Cancels A m b → Cancels A m (a · b)
      combine a b f g x e = g x (f _ (cong (pos m ℤ[ A ]·_) (sym (multiply A x a b)) ∙ e))

      factor : (p d : ℕ) → p · d ≡ m → Reduced p A → Cancels A m p
      factor p d q small = subst (λ u → Cancels A u p) q λ x e →
        multiply A x p d ∙ small _ (cong (pos p ℤ[ A ]·_)
          (sym (multiply A x p d) ∙ cong (λ j → pos j ℤ[ A ]· x) (·-comm p d)
            ∙ multiply A x d p) ∙ sym (multiply A _ p d) ∙ e)

      other : (p : ℕ) → ((x : fst A) → Period p A x → x ≡ A.1g) → Cancels A m p
      other p q x t = q _ (sym (multiply A x p m)
        ∙ cong (λ j → pos j ℤ[ A ]· x) (·-comm p m) ∙ multiply A x m p ∙ t)

  module Degree (n m : ℕ) where
    A = π'Gr (suc n) (S₊∙ 3)
    V = Sphere.value n
    Good : (L → L) → Type₀
    Good w = (v : S₊ (suc n) → L) → Period m A (V (w ∘ v)) → Period m A (V v)
    Stage : Type₀ → Type₀
    Stage X = Σ[ w ∈ (L → L) ] Good w × Kills w X

    private
      twice : ℕ → L → L
      twice d = power d ∘ power d

      abstract
        single : (d : ℕ) → Cancels A m d → Good (power d)
        single d e v t = e _ (cong (pos m ℤ[ A ]·_) (sym (scale n d v)) ∙ t)

        repeated : (d : ℕ) → Cancels A m d → Good (twice d)
        repeated d e v t = single d e v (single d e (power d ∘ v) t)

    abstract
      start : (r k : ℕ) (u : S₊ (suc r) → S₊ (suc r)) →
        DegreeOf r u (suc k) → Cancels A m (suc k) → Stage (P.cofib u)
      start r k u deg e = twice (suc k) , repeated (suc k) e ,
        On.move r k u deg (twice (suc k)) (On.square r (suc k))

      next : {X : Type₀} (r k : ℕ) (u : S₊ (2 + r) → X) (v : S₊ (3 + r) → P.cofib u) →
        DegreeOf (2 + r) (collapse ∘ v) (suc k) → Cancels A m (suc k) → Stage X → Stage (P.cofib v)
      next r k u v d e (w , c , h) = (fst a ∘ w) ,
        (λ g t → c g (fst (snd a) (w ∘ g) t)) ,
        Layer.combine (inc v ∘ inc u) (fst a) w h (snd (snd a))
        where
        a : Stage (P.cofib (inc v ∘ inc u))
        a = subst Stage (sym (ua (pair u v))) (start (2 + r) k (collapse ∘ v) d e)

      bound : {X : Type₀} → Stage X → (h : X → L) (v : S₊ (suc n) → X) →
        Period m A (V (h ∘ v))
      bound (w , c , t) h v = c _ (cong (pos m ℤ[ A ]·_)
        (zero n _ (T.map (λ q x → q (v x)) (t h))) ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· A (pos m))

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import FifteenCirclePrimes using (G; module ModelAt; module Seven)
open import FifteenJamesKernel using (H; cancel)
open import ThirteenBottomComplete using (eighteen-five)
open CircleIncidencePowers using (Cancels; module In; module Degree)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import CircleReach using (module From)
import StemSeven.InitialDegree as Initial
import CircleSixPair
import NineIncidence as Nine
import FifteenCircleFive as Five
import FifteenThird as Three

A = π'Gr 17 (S₊∙ 5)
private
  module X = GroupStr (snd G)
  module Y = GroupStr (snd A)
  two : (x : fst (C 2)) → Period 6 (C 2) x
  two x = multiply (C 2) x 3 2 ∙ cong (pos 3 ℤ[ C 2 ]·_) (Chart.period 1 _ idGroupEquiv x)
    ∙ rUnitℤ· (C 2) (pos 3)
  three : (x : fst (C 3)) → Period 6 (C 3) x
  three x = multiply (C 3) x 2 3 ∙ cong (pos 2 ℤ[ C 3 ]·_) (Chart.period 2 _ idGroupEquiv x)
    ∙ rUnitℤ· (C 3) (pos 2)

abstract
  six : (x : fst A) → Period 6 A x
  six x = let y = invEq (fst eighteen-five) x in
    cong (pos 6 ℤ[ A ]·_) (sym (secEq (fst eighteen-five) x))
    ∙ send {n = 6} (GroupEquiv→GroupHom eighteen-five) y
      (≡-× (≡-× (three (fst (fst y))) (two (snd (fst y)))) (two (snd y)))

  reduced : Reduced 2 G
  reduced x t = cancel _ (sym (snd (inverse 2 3 1 1 refl) A y (send {n = 2} H _ t))
    ∙ Y.·IdR _ ∙ cong (pos 3 ℤ[ A ]·_) (homPresℤ· H x (pos 2))
    ∙ sym (multiply A (fst H x) 3 2) ∙ six _) t
    where
    y : fst A
    y = fst H (pos 2 ℤ[ G ]· x)

private
  module P = In G 30 using (combine; factor; other)
  module D = Degree 16 30 using (Stage; bound; next; start)
  a₂ = P.factor 2 15 refl reduced
  a₃ = P.factor 3 10 refl Three.reduced
  a₄ = P.combine 2 2 a₂ a₂
  a₅ = P.factor 5 6 refl Five.reduced
  a₆ = P.combine 2 3 a₂ a₃
  a₇ = P.other 7 Seven.cancel
  a₈ = P.combine 2 4 a₂ a₄
  a₉ = P.combine 3 3 a₃ a₃

  module At (s : Nine.Model) where
    module J = ModelAt s using (module A₉; module FiveOrder; module M; connected; read)
    open Nine.Model s using (previous; a₁₇)
    open Model previous using (earlier; a₁₅; a₁₆)
    open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
    module E = Enhanced e using (a₁₀; a₃; a₄; a₅; a₆; a₇; a₈; a₉)
    abstract
      stages : D.Stage J.A₉.B
      stages = D.next 14 8 a₁₆ a₁₇ (Nine.Model.pointed s) a₉
        (D.next 12 7 a₁₄ a₁₅ (Model.pointed previous) a₈
        (D.next 10 6 a₁₂ a₁₃ (Long.pointed earlier) a₇
        (D.next 8 5 E.a₁₀ a₁₁ (CircleSixPair.On.pointed earlier) a₆
        (D.next 6 4 E.a₈ E.a₉ J.FiveOrder.pointed a₅
        (D.next 4 3 E.a₆ E.a₇ J.M.degree₄ a₄
        (D.next 2 2 E.a₄ E.a₅ J.M.degree₃ a₃
        (D.start 2 1 E.a₃ (Initial.On.pointed e) a₂)))))))

      bound : (x : fst G) → Period 30 G x
      bound x = T.rec (X.is-set _ _) (λ { (v , t) → cong (pos 30 ℤ[ G ]·_) (sym t)
        ∙ D.bound stages (fst ∘ J.read) v })
        (From.reach 14 J.read (isConnectedFunSubtr 18 1 _ J.connected) x)

abstract
  exponent : (x : fst G) → Period 30 G x
  exponent x = T.rec {A = Nine.Model} (X.is-set _ _) (λ s → At.bound s x) Nine.stages

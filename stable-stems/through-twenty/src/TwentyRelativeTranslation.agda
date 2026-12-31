{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentyRelativeTranslation where

-- Shift the degree-61 observation by Sq¹m over the entire input
-- space. This leaves the projection and the Sq⁴ track fixed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

private module ProductActionReading where
  -- In the range of the wedge-to-product comparison, an action on a
  -- product contributes the sum of its two restrictions to the graph.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomHom∙; coHomFun∙)
  open import HopfInvariantOne.Geometry.ProductCohomologyRange using
    (Product∙; left-inclusion; right-inclusion; module Binary)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom using (pres·)

  module Along (Y K : Pointed₀) (n m : ℕ)
    (c : isConnected (2 + n) (typ Y)) (d : isConnected (2 + m) (typ K))
    (j : Product∙ Y K →∙ Y) (w : K →∙ Y)
    (left : (y : typ Y) → fst j (y , pt K) ≡ y)
    (right : (k : typ K) → fst j (pt Y , k) ≡ fst w k)
    (f : Y →∙ K) where
    private
      P = Product∙ Y K
      i = left-inclusion Y K
      k = right-inclusion Y K
      p : P →∙ Y
      p = fst , refl
      q : P →∙ K
      q = snd , refl

    graph : Y →∙ P
    graph = (λ y → y , fst f y) , λ t → pt Y , snd f t
    action = j ∘∙ graph

    module At (r : ℕ) (h : 2 + r ≤ suc m + suc n) where
      private
        module T = Binary ℤ/2 r Y K n m c d h using (equivalence)
        module A = AbGroupStr (snd (coHomRedGr r ℤ/2 Y))
        module B = AbGroupStr (snd (coHomRedGr r ℤ/2 K))
        module C = AbGroupStr (snd (coHomRedGr r ℤ/2 P))
        module E = Exact.Functor ℤ/2 r
        e = fst T.equivalence
        module With (a : coHomRed r ℤ/2 Y) where
          b = coHomFun∙ r w a
          u = coHomFun∙ r p a
          v = coHomFun∙ r q b
          abstract
            first : coHomFun∙ r i (coHomFun∙ r j a) ≡ coHomFun∙ r i (u C.+ v)
            first = E.compose i j a ∙ E.homotopy (j ∘∙ i) (p ∘∙ i) left a
              ∙ sym (E.compose i p a) ∙ sym (A.+IdR _)
              ∙ cong (coHomFun∙ r i u A.+_) (sym (E.compose i q b ∙ E.homotopy (q ∘∙ i) (const∙ _ _) (λ _ → refl) b ∙ E.constant Y K b))
              ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} r i)) u v)

            last : coHomFun∙ r k (coHomFun∙ r j a) ≡ coHomFun∙ r k (u C.+ v)
            last = E.compose k j a ∙ E.homotopy (j ∘∙ k) w right a
              ∙ sym (E.compose k q b ∙ E.homotopy (q ∘∙ k) (idfun∙ K) (λ _ → refl) b ∙ E.identity K b)
              ∙ sym (B.+IdL _)
              ∙ cong (B._+ coHomFun∙ r k v) (sym (E.compose k p a ∙ E.homotopy (p ∘∙ k) (const∙ _ _) (λ _ → refl) a ∙ E.constant K Y a))
              ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} r k)) u v)

            compare : coHomFun∙ r j a ≡ u C.+ v
            compare = sym (retEq e (coHomFun∙ r j a)) ∙ cong (invEq e) (λ t → first t , last t)
              ∙ retEq e (u C.+ v)

      abstract
        formula : (a : coHomRed r ℤ/2 Y) → coHomFun∙ r action a ≡ a A.+ coHomFun∙ r f (coHomFun∙ r w a)
        formula a = sym (E.compose graph j a) ∙ cong (coHomFun∙ r graph) compare
          ∙ pres· (snd (coHomHom∙ {G = ℤ/2} r graph)) u v
          ∙ cong₂ A._+_ (E.compose graph p a ∙ E.homotopy (p ∘∙ graph) (idfun∙ Y) (λ _ → refl) a
            ∙ E.identity Y a) (E.compose graph q b ∙ E.homotopy (q ∘∙ graph) f (λ _ → refl) b)
          where open With a

open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath; isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺-natural)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import StableProfiles using (P3; P2; R3)
open import AdamsStage using (Spots; module State)
open import RelativeTrackAction using (K₆₀)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import AdamsTerms using (H)
import ReflectedCoextension

import RelativeTrackAction as Action
open import TwentyRelativeColumn using (module E; module U)
import TwentyRelativeStage
import TwentyRelativeSwitch
import TwentyFoldRead
open ST using (∣_∣₂)

module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
  (ready : State.Ready P3 42 X o 32)
  (presented : State.From.Presented P3 42 X o P2 R3 32)
  (v : TwentyRelativeStage.At.Realization l X o ready presented) where
  open TwentyFoldRead.On l X o using (module C; read)
  private
    module E′ = TwentyRelativeStage.M using (factors)
    module A = TwentyRelativeSwitch.On l X o (fst ready) using (j; connected; module At; F)
    module V = TwentyRelativeStage.At.W l X o ready presented using (module R; module E)
    c = isConnectedSubtr 40 3 V.E.connected
    a = fst (v (3 , tt))
    b = fst (v (4 , tt))
    d = fst (v (5 , tt))
    h = idfun∙ K₆₀
    module P = V.R 60 (23 , refl) using (module High; boundary)
    module Q = V.R 61 (22 , refl) using (module High; boundary)
    module R = V.R 63 (20 , refl) using (module High; boundary)
    module S = A.At ∣ a ∣₂ ∣ b ∣₂ ∣ d ∣₂
      (cong P.High.pull (sym (snd (v (3 , tt)))) ∙ P.boundary ∣ a ∣₂)
      (cong Q.High.pull (sym (snd (v (4 , tt)))) ∙ Q.boundary ∣ b ∣₂)
      (cong R.High.pull (sym (snd (v (5 , tt)))) ∙ R.boundary ∣ d ∣₂) K₆₀ Action.small ∣ h ∣₂
      using (module A; module With)

    Y = C.next
    m = C.m ∘∙ (C.p ∘∙ C.projection)
    module V₃ = AbGroupStr (snd (H Y 60))
    module V₄ = AbGroupStr (snd (H Y 61))
    module V₅ = AbGroupStr (snd (H Y 63))
    open IsGroupHom using (pres1)
    abstract
      cF : isConnected 3 (typ A.F)
      cF = connected-sigma 3 (isConnectedSubtr 3 58 (isConnectedEM {G' = ℤ/2} 60))
        (λ z → isConnectedPath 3 (isConnectedSubtr 4 61 (isConnectedEM {G' = ℤ/2} 64))
          (fst (Sq⁺∙ 60 4) z) _)

  record Translation (θ : Y →∙ Y) (extra : Type) : Type where
    field
      projection : C.projection ∘∙ θ ≡ C.projection
      fold : ∣ read ∘∙ θ ∣₂ ≡ ∣ read ∣₂
      row0 : ∣ fst (v (0 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (0 , tt)) ∣₂
      row1 : ∣ fst (v (1 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (1 , tt)) ∣₂
      row2 : ∣ fst (v (2 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂
      row3 : ∣ a ∘∙ θ ∣₂ ≡ ∣ a ∣₂
      row4 : extra
      row5 : ∣ d ∘∙ θ ∣₂ ≡ ∣ d ∣₂

  Result : (Y →∙ Y) → Type
  Result θ = Translation θ (∣ b ∘∙ θ ∣₂ ≡ ∣ b ∣₂ V₄.+ SqRed⁺ 60 1 ∣ m ∣₂)
  module Result {θ : Y →∙ Y} (z : Result θ) where
    open Translation z public

  private
    module With (g : S.A.S →∙ E.factors (6 , tt))
      (e : ∣ g ∣₂ ≡ fst (U.up 60 {A = K₆₀}) ∣ h ∣₂) where
      module J = S.With g e using (w; three; four; five)
      z : typ K₆₀ → fst C.F.q (pt C.B) ≡ pt E.L
      z k = snd (fst J.w k)
      zero : z (pt K₆₀) ≡ snd C.F.q
      zero i = snd (snd J.w i)
      module W = Action.Over C.F.q K₆₀ z zero using (act; left; right)
      module P₀ = ProductActionReading.Along Y K₆₀ 41 59 V.E.connected Action.connected
        W.act J.w W.left W.right m using (graph; action; module At)
      θ = P₀.action

      abstract
        proj : C.projection ∘∙ θ ≡ C.projection
        proj = ΣPathP (refl , cong (_∙ snd C.projection)
          (cong-∙ (fst C.projection) (cong (fst W.act) (snd P₀.graph)) (snd W.act)
            ∙ sym (rUnit refl)) ∙ sym (rUnit refl))

        compare : ∣ read ∘∙ θ ∣₂ ≡ ∣ read ∣₂
        compare = ReflectedCoextension.point cF (read ∘∙ θ) read
          (funExt λ y → cong (fst read) (W.left y))
        low0 : ∣ fst (v (0 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (0 , tt)) ∣₂
        low0 = P₀.At.formula 46 (54 , refl) ∣ f ∣₂
          ∙ cong (∣ f ∣₂ R′.+_) (cong (coHomFun∙ 46 m) (Action.small 44 (13 , refl) ∣ f ∘∙ J.w ∣₂)
            ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 46 m))) ∙ R′.+IdR _
          where
          module R′ = AbGroupStr (snd (H Y 46))
          f : Y →∙ E′.factors (0 , tt)
          f = fst (v (0 , tt))
        low1 : ∣ fst (v (1 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (1 , tt)) ∣₂
        low1 = P₀.At.formula 53 (47 , refl) ∣ f ∣₂
          ∙ cong (∣ f ∣₂ R′.+_) (cong (coHomFun∙ 53 m) (Action.small 51 (6 , refl) ∣ f ∘∙ J.w ∣₂)
            ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 53 m))) ∙ R′.+IdR _
          where
          module R′ = AbGroupStr (snd (H Y 53))
          f : Y →∙ E′.factors (1 , tt)
          f = fst (v (1 , tt))
        low2 : ∣ fst (v (2 , tt)) ∘∙ θ ∣₂ ≡ ∣ fst (v (2 , tt)) ∣₂
        low2 = P₀.At.formula 55 (45 , refl) ∣ f ∣₂
          ∙ cong (∣ f ∣₂ R′.+_) (cong (coHomFun∙ 55 m) (Action.small 53 (4 , refl) ∣ f ∘∙ J.w ∣₂)
            ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 55 m))) ∙ R′.+IdR _
          where
          module R′ = AbGroupStr (snd (H Y 55))
          f : Y →∙ E′.factors (2 , tt)
          f = fst (v (2 , tt))
        three : ∣ a ∘∙ θ ∣₂ ≡ ∣ a ∣₂
        three = P₀.At.formula 60 (40 , refl) ∣ a ∣₂
          ∙ cong (∣ a ∣₂ V₃.+_) (cong (coHomFun∙ 60 m) J.three ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 60 m)))
          ∙ V₃.+IdR _
        four : ∣ b ∘∙ θ ∣₂ ≡ ∣ b ∣₂ V₄.+ SqRed⁺ 60 1 ∣ m ∣₂
        four = P₀.At.formula 61 (39 , refl) ∣ b ∣₂
          ∙ cong (∣ b ∣₂ V₄.+_) (cong (coHomFun∙ 61 m) J.four
            ∙ SqRed⁺-natural 60 1 m ∣ h ∣₂ ∙ cong (SqRed⁺ 60 1) (cong ∣_∣₂ (∘∙-idʳ m)))
        five : ∣ d ∘∙ θ ∣₂ ≡ ∣ d ∣₂
        five = P₀.At.formula 63 (37 , refl) ∣ d ∣₂
          ∙ cong (∣ d ∣₂ V₅.+_) (cong (coHomFun∙ 63 m) J.five ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 63 m)))
          ∙ V₅.+IdR _

  -- An actual suspension of the identity fixes the sixth track.
  -- All six row identities hold for this particular self-map.
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
  open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
  private
    module Turn = With (cup-suspend 60 h) (cup-suspension-standard 60 ∣ h ∣₂)
      using (θ; proj; compare; low0; low1; low2; three; four; five)
  turn : Y →∙ Y
  turn = Turn.θ

  abstract
    realizes : Result turn
    realizes = record
      { projection = Turn.proj
      ; fold = Turn.compare
      ; row0 = Turn.low0
      ; row1 = Turn.low1
      ; row2 = Turn.low2
      ; row3 = Turn.three
      ; row4 = Turn.four
      ; row5 = Turn.five
      }

    exists : T.∥ Σ[ θ ∈ (Y →∙ Y) ] Result θ ∥₁
    exists = T.∣ turn , realizes ∣₁

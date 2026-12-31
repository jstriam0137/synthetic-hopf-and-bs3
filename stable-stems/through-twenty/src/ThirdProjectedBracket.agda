{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdProjectedBracket where

-- For a ternary class w on S⁵ with nonzero double suspension,
-- every value of ⟨α₁(3)♭,3,w⟩ has nonzero cubic James invariant.
-- Only the bottom comparison of the James fibre is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)

private module TodaPrimitiveProjection where
  -- Let f : X → Y be a fibration up to replacement. If g has
  -- order three and no lift of order dividing three, every value
  -- in ⟨f, g, 3⟩ is primitive modulo three. Shuffling then detects
  -- the projection of ⟨g, 3, w⟩ by precomposition with Σw.
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (ℤ; pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import ThreeByThree using (Period)
  import StemSeven.EtaPre as Pre
  import ThirdPrimitive
  import TodaOrientedBoundary as Boundary
  import HigherStems.TodaNullVariation as Variation
  import NineSpectrumShuffle
  import TodaIndeterminacy
  open IsGroupHom

  module At {n : ℕ} {X Y : Pointed₀} (f : X →∙ Y) (g : S₊∙ (suc (suc n)) →∙ X) where
    module Q = π'LES f
    module B = Boundary.At (suc n) f using (δ)
    K = π'Gr (suc n) Q.fib
    H = π'Gr (suc (suc n)) Y
    p = Q.fib→A (suc n)
    d = degree (suc n) 3
    module L = TodaIndeterminacy.Spheres f g d
    Excludes = (v : fst K) → Period 3 K v → ¬ (fst p v ≡ ∣ g ∣₂)
    Primitive : fst H → Type₀
    Primitive z = (x : fst H) → ¬ (z ≡ pos 3 ℤ[ H ]· x)

    module From (cy : isConnected 3 (typ Y)) (cf : isConnectedFun 3 (fst f))
        (exclude : Excludes) where
      private
        module P = Variation.SameLeftClass f (f ∘∙ idfun∙ X) g d using (member)
        module A = GroupStr (snd H)
        abstract
          projects : (y : fst H) → isInKer p (fst B.δ y)
          projects = S.elim (λ _ → S.isSetPathImplicit) λ u →
            cong ∣_∣₂ (constantPointed≡ _ refl)
        module D = ThirdPrimitive.Obstruction B.δ p (π'-comm n {A = Q.fib}) projects using (indivisible)

      abstract
        detects : (z : fst H) → L.K.Member z → Primitive (A.inv z)
        detects z t x q = T.rec isProp⊥ (λ { (v , e , a) →
          D.indivisible (A.inv z) ∣ v ∣₂ (sym (source-degree (suc n) 3 v) ∙ a)
            (λ u r b → exclude u r (b ∙ e ∙ cong ∣_∣₂ (∘∙-idʳ g))) x q })
          (Boundary.witness (suc n) f cy cf (idfun∙ X) g d z
            (P.member (sym (cong ∣_∣₂ (∘∙-idˡ f))) z t))

      module Right {m : ℕ} (w : S₊∙ (suc m) →∙ S₊∙ (suc (suc n))) where
        module R = TodaIndeterminacy.Spheres g d w using (module K; agree)
        pre = Pre.With.At.by w Y
        post = π'∘∙Hom (suc m) f
        private
          module M = NineSpectrumShuffle.At f g d w using (module L; module With)
          V = π'Gr (suc m) Y
          module G = GroupStr (snd V)

        abstract
          nonzero : ∣ f ∘∙ g ∣₂ ≡ 1π' (suc (suc n)) →
            (t : fst H) → ((y : fst H) → Σ[ k ∈ ℤ ] y ≡ k ℤ[ H ]· t) →
            Period 3 V (fst pre t) → ¬ isInKer pre t →
            (x : R.K.Classes) → R.K.Member x → ¬ isInKer post x
          nonzero p t gen per live x a e = T.rec2 isProp⊥
            (λ { l (b , c , u) → let y = M.L.value l b in let k , eq = gen (A.inv y) in
              live (ThirdPrimitive.Action.detect (π'-comm (suc n) {A = Y}) pre t per _
                (detects y (transport (L.agree _) T.∣ l , b , refl ∣₁))
                (presinv (snd pre) y ∙ cong G.inv (M.With.shuffle l b c cy
                  ∙ cong G.inv (cong (fst post) u ∙ e) ∙ GroupTheory.inv1g V) ∙ GroupTheory.inv1g V)
                k eq) })
            (Iso.fun S.PathIdTrunc₀Iso p) (transport (sym (R.agree x)) a)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupHom; compGroupHom; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree)
open import MultipleLift using (Divides)
open import ThreeByThree using (send; Period)
import TorsionLifts as L
import SphereLoopGenerator
module Projection = TodaPrimitiveProjection
import HigherStems.Toda as Toda
open IsGroupHom

Y = Ω (S₊∙ 3)
Z = Ω (S₊∙ 7)
R = π'Gr 4 Y
B = π'Gr 16 Y
W = π'Gr 15 (S₊∙ 5)
E² = compGroupHom (suspMapπ'Hom {A = S₊∙ 5} 15) (suspMapπ'Hom {A = S₊∙ 6} 16)
d = degree 4 3
First = S₊∙ 5 →∙ Y
Last = S₊∙ 16 →∙ S₊∙ 5
Primitive : fst R → Type₀
Primitive x = (z : fst R) → ¬ (x ≡ pos 3 ℤ[ R ]· z)
module Bracket (g : First) (w : Last) = Toda.Bracket g d w

module At (h : Y →∙ Z) (g : First) where
  module A = Projection.At h g
  module Q = π'LES h
  post = π'∘∙Hom 16 h

  abstract
    exclude : {X : Pointed₀} (q : X →∙ S₊∙ 5) (k : X →∙ Q.fib) →
      Divides 3 (π'∘∙Hom 4 q) → Divides 3 (π'∘∙Hom 4 k) → Primitive ∣ g ∣₂ → A.Excludes
    exclude q k ds df prim x a e = T.rec isProp⊥ (λ { (z , r , b) →
      T.rec isProp⊥ (λ { (y , c) → let u = compGroupHom (π'∘∙Hom 4 k) A.p in
        prim (fst u y) (sym e ∙ cong (fst A.p) (sym b)
          ∙ cong (fst u) (sym c) ∙ homPresℤ· u y (pos 3)) })
        (L.kernel (π'∘∙Hom 4 q) 3 ds z (SphereLoopGenerator.free 4 2 _
          (send {n = 3} (π'∘∙Hom 4 q) z r))) })
      (L.lift (π'∘∙Hom 4 k) 3 df x a)

  private
    module V = SphereLoopGenerator.At 4 using (module A; evaluates; generates; unit)
    down = GroupIso→GroupHom (V.A.adj 16)
    up = GroupIso→GroupHom (invGroupIso (V.A.adj 16))
    abstract
      cy : isConnected 7 (typ Z)
      cy = isConnectedPath 7 (sphereConnected 7) _ _

      ch : isConnectedFun 3 (fst h)
      ch = isConnectedFunCancel' (fst h) (λ _ → tt) 3
        (isConnected→isConnectedFun _ (isConnectedSubtr 4 3 cy))
        (isConnected→isConnectedFun _ (isConnectedPath 3 (sphereConnected 3) _ _))
        where
        open import Cubical.Data.Unit using (tt)

  module From (no : A.Excludes) (null : ∣ h ∘∙ g ∣₂ ≡ 1π' 5) (w : Last) where
    private module P = A.From.Right (isConnectedSubtr 3 4 cy) ch no w
    abstract
      detects : Period 3 W ∣ w ∣₂ → ¬ isInKer E² ∣ w ∣₂ →
        (x : fst B) → Bracket.Member g w x → ¬ isInKer post x
      detects per live = P.nonzero null V.unit V.generates
        (cong (pos 3 ℤ[ π'Gr 16 Z ]·_) (V.evaluates w)
          ∙ send {n = 3} (compGroupHom E² down) ∣ w ∣₂ per)
        (λ z → live (sym (Iso.ret (fst (V.A.adj 16)) _)
          ∙ cong (fst up) (sym (V.evaluates w) ∙ z) ∙ pres1 (snd up)))

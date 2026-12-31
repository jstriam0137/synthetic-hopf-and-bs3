{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryMooreTop where

-- With coefficients ΩSⁿ⁺² the top map of the binary Moore space
-- M(Sⁿ,2) has one nonzero possible value. This comparison uses
-- the adjunction on the top sphere and the pointwise loop law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LowMoore using (module Space)
open import SuspendedCofiber using (module Additivity; module Exactness)
import Puppe
open S using (∣_∣₂)

private
  module Order (G : Group₀) (x : fst G) (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)) where
    module A = GroupStr (snd G)
    Values : fst G → Type₀
    Values v = (v ≡ A.1g) ⊎ (v ≡ x)
    abstract
      duplicate : x A.· x ≡ A.1g
      duplicate = cong (x A.·_) (sym (A.·IdR x)) ∙ two

      step : {y : fst G} → Values y → Values (x A.· y)
      step = Sum.rec (λ r → Sum.inr (cong (x A.·_) r ∙ A.·IdR _))
        (λ r → Sum.inl (cong (x A.·_) r ∙ duplicate))

      reverse : A.inv x ≡ x
      reverse = sym (GroupTheory.invUniqueL G {g = x} {h = x} duplicate)

    cases : (k : ℤ) → Values (k ℤ[ G ]· x)
    cases (pos zero) = Sum.inl refl
    cases (pos (suc n)) = step (cases (pos n))
    cases (negsuc zero) = Sum.inr reverse
    cases (negsuc (suc n)) = subst Values (cong (A._· (negsuc n ℤ[ G ]· x)) (sym reverse))
      (step (cases (negsuc n)))

module At (n : ℕ) where
  module M = Space (suc n) 2
  m = suc (suc n)
  X = S₊∙ (suc m)
  Y = S₊∙ (suc (suc m))
  private module L = Puppe.Loops Y
  module V = M.Into (Ω Y) using (high; killed)
  module P = Puppe.Spheres X using (natural; sphere)
  φ = P.sphere m
  identity = ∣ idfun∙ Y ∣₂
  D = π'Gr (suc m) Y
  Z = L.H M.M
  q = compGroupHom (GroupEquiv→GroupHom φ) (L.pull M.top)
  axis = fst q identity

  private
    abstract
      two : pos 2 ℤ[ Z ]· axis ≡ ∣ const∙ _ _ ∣₂
      two = sym (homPresℤ· (L.pull M.top) u (pos 2)) ∙ V.killed (pos 2 ℤ[ L.H X ]· u) T.∣ u ,
        sym (homPresℤ· (Additivity.start m Y) u (pos 2)) ∣₁
        where
        u : fst V.high
        u = fst (fst φ) identity

    module O = Order Z axis two using (Values; cases)

    abstract
      fold : (u : fst V.high) → O.Values (fst (L.pull M.top) u)
      fold u = by (πₙ'Sⁿ-gen-by-idfun (suc m) (invEq (fst φ) u))
        where
        by : Σ[ k ∈ ℤ ] invEq (fst φ) u ≡ k ℤ[ D ]· identity → O.Values (fst (L.pull M.top) u)
        by (k , p) = subst O.Values (sym (homPresℤ· q identity k) ∙ cong (fst q) (sym p)
          ∙ cong (fst (L.pull M.top)) (secEq (fst φ) u)) (O.cases k)

  abstract
    read : (f : M.M →∙ Ω Y) → ∣ f ∘∙ M.bottom ∣₂ ≡ 1π' m →
      ¬ (∣ f ∣₂ ≡ ∣ const∙ _ _ ∣₂) → ∣ f ∣₂ ≡ axis
    read f off live = T.rec (S.squash₂ _ _) (λ { (v , t) → from v t })
      (Exactness.Factor.through-top M.degree f off)
      where
      from : (v : X →∙ Ω Y) → ∣ v ∘∙ M.top ∣₂ ≡ ∣ f ∣₂ → ∣ f ∣₂ ≡ axis

      from v q = Sum.rec (λ r → Empty.rec (live r)) (λ r → r)
        (subst O.Values q (fold ∣ v ∣₂))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import SevenFibreHopf using (module Adj)
  import StemSeven.EtaPre as Pre

  abstract
    evaluate : (k : ℕ) (f : M.M →∙ Ω Y) → ∣ f ∣₂ ≡ axis →
      (u : S₊∙ (suc k) →∙ M.M) (x : S₊∙ (suc k) →∙ X) → M.top ∘∙ u ≡ x →
      fst (Adj.up X k) ∣ f ∘∙ u ∣₂ ≡ ∣ suspMap k x ∣₂
    evaluate k f t u x p = cong (fst (Adj.up X k))
      (cong (S.map (_∘∙ u)) t ∙ cong ∣_∣₂
        (∘∙-assoc a M.top u ∙ cong (a ∘∙_) p)
      ∙ P.natural k m x (idfun∙ Y))
      ∙ Iso.sec (fst (Adj.adj X k)) _
      ∙ cong ∣_∣₂ (∘∙-idʳ (Pre.With.straight x) ∙ Pre.With.to-normal x)
      where
      a : X →∙ Ω Y
      a = Cubical.Homotopy.Group.SuspensionMap.botᵣ⁻ {A = X} (suc m) (idfun∙ Y)

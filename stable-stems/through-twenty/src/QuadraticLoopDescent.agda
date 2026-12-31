{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuadraticLoopDescent where

-- For n ≥ 3, a map out of ΩSⁿ⁺¹ to a 2n-type extends across the
-- next two looped units if its restriction to the adjoint of the
-- Whitehead square is null. A merely given nullhomotopy suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→; Ω→∘∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence; loop-fiber-projection)
import StemSeven.RimRunSquare as Rim
open import LoopExtension using (module Descent)

module At (r : ℕ) where
  private
    n = 3 + r
    m = n + n
    a = (2 + r) + n
  Source = Ω (S₊∙ (suc n))
  Target = Ω (Ω (Ω (S₊∙ (3 + n))))
  inclusion : Source →∙ Target
  inclusion = Ω^→ 2 (toSuspPointed (S₊∙ (2 + n))) ∘∙ Ω→ (toSuspPointed (S₊∙ (suc n)))

  private module R = Rim.At (2 + r)
  adjoint : S₊∙ m →∙ Source
  adjoint = Ω→ R.W.w ∘∙ toSuspPointed (S₊∙ m)

  private
    module B = R.M
    module Read = B.J₂.LoopComparison (suc n) (sphereConnected (suc n))
      (isConnectedSubtr 2 n (subst (λ k → isConnected k (S₊ (suc n)))
        (+-comm 2 n) (sphereConnected (suc n))))
    f = Ω→ B.bottom
    g = Ω^→ 2 (toSuspPointed (S₊∙ (2 + n))) ∘∙ Ω→ B.read
    F = fiber∙ f
    projection : F →∙ Source
    projection = fst , refl
    e = loop-fiber-equivalence 1 B.bottom
    cover : S₊∙ m →∙ F
    cover = ≃∙map e ∘∙ (Ω→ B.rim ∘∙ toSuspPointed (S₊∙ m))

    abstract
      connected : isConnectedFun (suc m) (fst f)
      connected = isConnectedΩ^→ (suc m) 1 B.bottom
        (inrConnected (2 + m) (λ _ → tt) (fold⋁ ∘ B.J₂.W)
          (isConnected→isConnectedFun (2 + m) (isConnectedRetractFromIso (2 + m)
            (IsoSphereJoin n n) (sphereConnected (suc m)))))

      base : isConnected 2 (typ (Ω B.stage))
      base = isConnectedFun→isConnected 2 (isConnectedFunCancel (fst f) (λ _ → tt) 1
        (isConnectedFun≤ 1 (suc m) _ (m , +-comm m 1) connected)
        (isConnected→isConnectedFun 2 (isConnectedSubtr 2 (2 + r)
          (subst (λ l → isConnected l (typ Source)) (+-comm 2 (2 + r))
            (isConnectedPath (suc n) (sphereConnected (suc n)) _ _)))))

      high : isConnectedFun (2 + m) (fst g)
      high = isConnectedComp _ _ (2 + m)
        (isConnectedΩ^→ (3 + m) 2 (toSuspPointed (S₊∙ (2 + n)))
          (isConnectedFun≤ (4 + m) ((2 + n) + (2 + n)) _ (0 , solveℕ!)
            (isConnectedσ (suc n) {A = S₊∙ (2 + n)} (sphereConnected (2 + n)))))
        (isConnectedΩ^→ (2 + m) 1 B.read
          (isConnectedFun≤ (3 + m) (3 · suc n) _ (n , solveℕ!) B.read-connected))

      onto : isConnectedFun (suc m) (fst cover)
      onto = isConnectedComp _ _ (suc m) (isEquiv→isConnected _ (snd (fst e)) _)
        (isConnectedComp _ _ (suc m)
          (isConnectedΩ^→ (suc m) 1 B.rim
            (isConnectedFun≤ (2 + m) B.t _ (2 + r , solveℕ!) B.rim-connected))
          (isConnectedFun≤ (suc m) (m + m) _ (a , solveℕ!) (isConnectedσ a {A = S₊∙ m} (sphereConnected m))))

      agree : B.read ∘∙ B.bottom ≡ toSuspPointed (S₊∙ (suc n))
      agree = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt Read.bottom-is-suspension-unit)

      triangle : (x : typ Source) → fst g (fst f x) ≡ fst inclusion x
      triangle x = cong (fst (Ω^→ 2 (toSuspPointed (S₊∙ (2 + n))))) (cong (λ h → fst h x)
        (sym (Ω→∘∙ B.read B.bottom) ∙ cong Ω→ agree))

      proj : projection ∘∙ ≃∙map e ≡ Ω→ R.forget
      proj = loop-fiber-projection 1 B.bottom

      looped : Ω→ R.forget ∘∙ Ω→ B.rim ≡ Ω→ R.W.w
      looped = sym (Ω→∘∙ R.forget B.rim) ∙ cong Ω→ R.compare

      projects : (s : S₊ m) → fst (fst cover s) ≡ fst adjoint s
      projects s = cong (λ h → fst h (fst (Ω→ B.rim) (fst (toSuspPointed (S₊∙ m)) s)))
        proj ∙ cong (λ h → fst h (fst (toSuspPointed (S₊∙ m)) s)) looped
  private
    module Along {A B C S : Type₀} (f : A → B) (g : B → C) (h : A → C)
      (b : B) (c : isConnected 2 B) (cf : isConnectedFun (suc m) f) (cg : isConnectedFun (2 + m) g)
      (e : (x : A) → g (f x) ≡ h x)
      (p : S → fiber f b) (cp : isConnectedFun (suc m) p)
      (t : S → A) (q : (s : S) → fst (p s) ≡ t s) where
      abstract
        run : {Z : Type₀} → isOfHLevel (2 + m) Z → (u : A → Z) →
          T.∥ Σ[ z ∈ Z ] ((s : S) → u (t s) ≡ z) ∥₁ →
          Σ[ v ∈ (C → Z) ] v ∘ h ≡ u
        run {Z} level u null = v , funExt λ x →
          cong v (sym (e x)) ∙ funExt⁻ (Iso.sec i (fst d)) (f x) ∙ funExt⁻ (snd d) x
          where
          small : T.∥ Σ[ z ∈ Z ] ((x : fiber f b) → u (fst x) ≡ z) ∥₁
          small = T.map (λ { (z , a) → z , Iso.inv (elim.isIsoPrecompose p (suc m)
            (λ x → (u (fst x) ≡ z) , isOfHLevelPath' (suc m) level _ _) cp)
            (λ s → cong u (q s) ∙ a s) }) null
          d : Σ[ w ∈ (B → Z) ] w ∘ f ≡ u
          d = Descent.descend (suc m) f cf b c level u small
          i : Iso (C → Z) (B → Z)
          i = elim.isIsoPrecompose g (2 + m) (λ _ → Z , level) cg
          v : C → Z
          v = Iso.inv i (fst d)

  abstract
    extend-over : {Z : Type₀} → isOfHLevel (2 + m) Z → (u : typ Source → Z) →
      T.∥ Σ[ z ∈ Z ] ((s : S₊ m) → u (fst adjoint s) ≡ z) ∥₁ →
      Σ[ v ∈ (typ Target → Z) ] v ∘ fst inclusion ≡ u
    extend-over = Along.run (fst f) (fst g) (fst inclusion) (pt (Ω B.stage)) base connected high
      triangle (fst cover) onto (fst adjoint) projects

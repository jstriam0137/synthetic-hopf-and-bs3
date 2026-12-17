{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedCone where

private
  module MixedReversal where
    -- Simultaneous reversal in the two variables of a reduced map
    -- Sⁿ × Sᵐ → ΩZ cancels. No coherent choices on the intersection
    -- of the axes are needed.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso)
    open import Cubical.Foundations.HLevels hiding (extend)
    open import Cubical.Foundations.Path using (sym≡cong-sym; compPathr-cancel)
    open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; invSphere)
    open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)

    private
      module Invert (n : ℕ) (Z : Pointed₀) where
        X = S₊∙ (suc n)
        X' = S₊∙ (suc (suc n))
        Y = Ω Z
        adj = ΩSuspAdjointIso {A = X} {B = Y}
        direct : (g : X →∙ Ω Y) (x : typ X') →
          fst (Iso.fun adj g) (invSphere x) ≡ sym (fst (Iso.fun adj g) x)
        direct g north = refl
        direct g south = refl
        direct g (merid a i) j = sym≡cong-sym (fst g a) j i

        abstract
          reflects : (f : typ X' → typ Y) → f (pt X') ≡ refl →
            (x : typ X') → f (invSphere x) ≡ sym (f x)
          reflects f p x = sym (cong (λ h → fst h (invSphere x)) r)
            ∙ direct (Iso.inv adj (f , p)) x ∙ cong (λ h → sym (fst h x)) r
            where
            r : Iso.fun adj (Iso.inv adj (f , p)) ≡ (f , p)
            r = Iso.sec adj (f , p)

      level : (n : ℕ) (Y : Pointed₀) → isOfHLevel (n + 6) (typ Y) →
        isOfHLevel 6 (S₊∙ (suc n) →∙ Y)
      level zero Y e = isOfHLevel→∙ 6 e
      level (suc n) Y e = isOfHLevelRetractFromIso 6
        (invIso (ΩSuspAdjointIso {A = S₊∙ (suc n)} {B = Y}))
        (level n (Ω Y) (isOfHLevelPath' (n + 6) e _ _))

    abstract
      both : (Z : Pointed₀) (h : S₊ 11 → S₊ 3 → typ (Ω Z)) →
        ((y : S₊ 3) → h (ptSn 11) y ≡ refl) → ((x : S₊ 11) → h x (ptSn 3) ≡ refl)
        → (x : S₊ 11) (y : S₊ 3) → h (invSphere x) (invSphere y) ≡ h x y
      both Z h p q x y = Invert.reflects 9 Z (λ v → h v (invSphere y)) (p _) x
        ∙ cong sym (Invert.reflects 1 Z (h x) (q x) y)

    module Extend (Z : Pointed₀) (l : isOfHLevel 16 (typ (Ω Z)))
        {U : Type₀} (d : S₊ 3 → U) (c : isConnectedFun 5 d)
        (h : S₊ 11 → U → typ (Ω Z)) (zeroes : (x : S₊ 11) (u : S₊ 3) → h x (d u) ≡ refl) where
      private
        centered : U → S₊∙ 11 →∙ Ω Z
        fst (centered u) x = h x u ∙ sym (h (ptSn 11) u)
        snd (centered u) = rCancel _

        goal : U → Type₀
        goal u = centered u ≡ const∙ _ _

        on : (y : S₊ 3) → goal (d y)
        on y = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
          cong₂ _∙_ (zeroes x y) (cong sym (zeroes _ y)) ∙ sym (rUnit refl))

        extend : (u : U) → goal u
        extend = Iso.inv (elim.isIsoPrecompose d 5
          (λ u → goal u , isOfHLevelPath' 5 (level 10 (Ω Z) l) _ _) c) on

      abstract
        constant : (x : S₊ 11) (u : U) → h x u ≡ h (ptSn 11) u
        constant x u = sym (compPathr-cancel (h (ptSn 11) u) (h x u))
          ∙ cong (_∙ h (ptSn 11) u) (λ i → fst (extend u i) x)
          ∙ sym (Cubical.Foundations.GroupoidLaws.lUnit _)

-- Compare the two actions on the fibre of a cone inclusion. The
-- attaching sphere and the first family of loops are both reversed.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using
  (rUnit; lUnit; rCancel; cong-∙; cong-∙∙; doubleCompPath-elim; assoc)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; invSphere; σS; σ-invSphere)
open import Cubical.HITs.Susp using (toSuspPointed; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import GridSphereReflection using (reflection)

private
  reflect : (u : S₊ 3) → cong (fst reflection) (σS u) ≡ σS (invSphere u)
  reflect u = cong-∙ (fst reflection) (merid u) (sym (merid (ptSn 3)))
    ∙ cong (sym (σS u) ∙_) (cong sym (cong sym (rCancel (merid (ptSn 3)))))
    ∙ sym (rUnit _) ∙ sym (σ-invSphere 2 u)

module On {N : Type₀} (t : S₊ 11 → N) (b : S₊ 4 → N)
    (cn : isConnected 5 N) (cb : isConnectedFun 6 b)
    (r : N → N) (rt : r ∘ t ≡ t ∘ invSphere) (rb : r ∘ b ≡ b ∘ fst reflection) where

  C = P.cofib∙ t
  o = pt C
  p : N → typ C
  p = P.inr
  K = fiber p o
  W = typ (Ω C)
  a : (x : S₊ 11) → p (t x) ≡ o
  a x = sym (P.push x)
  lift : S₊ 11 → K
  lift x = t x , a x

  e : typ C → typ C
  e (P.inl tt) = o
  e (P.inr x) = p (r x)
  e (P.push x i) = (cong p (funExt⁻ rt x) ∙ a (invSphere x)) (~ i)

  change : K → K
  change (y , u) = r y , cong e u

  private
    act : K → W → K
    act (y , u) v = y , u ∙ v
    run : S₊ 11 → W → K
    run x = act (lift x)
    abstract
      acts : (x : S₊ 11) (u : W) → change (run x u) ≡ run (invSphere x) (cong e u)
      acts x u = cong (r (t x) ,_) (cong-∙ e (a x) u)
        ∙ cong (λ z → act z (cong e u))
          (ΣPathP (funExt⁻ rt x , λ i → compPath-filler'
            (cong p (funExt⁻ rt x)) (a (invSphere x)) (~ i)))

      cp : isConnectedFun 12 p
      cp = inrConnected 12 (λ _ → tt) t (isConnected→isConnectedFun 12 (sphereConnected 11))

      cc : isConnected 5 (typ C)
      cc = isConnectedCofib 3 {f = t} (isConnectedFunCancel' t (λ _ → tt) 4
        (isConnected→isConnectedFun 5 cn)
        (isConnected→isConnectedFun 4 (isConnectedSubtr 4 8 (sphereConnected 11))))

  module At (η : p (b (ptSn 4)) ≡ o) where
    i : S₊∙ 4 →∙ C
    i = p ∘ b , η
    d = Ω→ i ∘∙ toSuspPointed (S₊∙ 3)

    private
      abstract
        enough : isConnectedFun 5 (fst d)
        enough = isConnectedComp _ _ 5
          (isConnectedΩ→ 5 i (isConnectedComp p b 6 (isConnectedFunSubtr 6 6 _ cp) cb))
          (isConnectedFunSubtr 5 1 _ (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)))

        base : T.∥ lift (ptSn 11) ≡ (b (ptSn 4) , η) ∥₁
        base = Tr.rec T.squash₁ T.∣_∣₁ (fst
          (isConnectedPath 1 (isConnectedSubtr 2 10 (cp o)) _ _))

        flip : T.∥ ((u : S₊ 3) → cong e (fst d u) ≡ fst d (invSphere u)) ∥₁
        flip = Tr.rec T.squash₁ (λ h → T.∣ move h ∣₁)
          (fst (isConnectedPathP 1 {A = λ j → p (rb j (ptSn 4)) ≡ o}
            (isConnectedPath 2 (isConnectedSubtr 3 2 cc) _ _) (cong e η) η))
          where
          move : PathP (λ j → p (rb j (ptSn 4)) ≡ o) (cong e η) η →
            (u : S₊ 3) → cong e (fst d u) ≡ fst d (invSphere u)
          move h u = cong-∙∙ e (sym η) (cong (p ∘ b) (σS u)) η
            ∙ (λ j → sym (h j) ∙∙ cong (p ∘ rb j) (σS u) ∙∙ h j)
            ∙ cong (λ v → sym η ∙∙ cong (p ∘ b) v ∙∙ η) (reflect u)

        fixed : (v : S₊ 3) → act (b (ptSn 4) , η) (fst d v) ≡ (b (ptSn 4) , η)
        fixed v = cong (b (ptSn 4) ,_) (cong (η ∙_)
            (doubleCompPath≡compPath (sym η) (cong (p ∘ b) (σS v)) η)
            ∙ compPathl-cancel η _) ∙ ΣPathP (cong b (σS v) ,
            λ j → compPath-filler' (cong (p ∘ b) (σS v)) η (~ j))

    module Out (Z : Pointed₀) (l : isOfHLevel 16 (typ (Ω Z)))
      (f : K → typ (Ω Z)) (zero : (x : S₊ 11) → f (lift x) ≡ refl) where
      private
        h : K → typ (Ω Z)
        h z = f (change z) ∙ sym (f z)

        module Extend (w : lift (ptSn 11) ≡ (b (ptSn 4) , η))
          (s : (u : S₊ 3) → cong e (fst d u) ≡ fst d (invSphere u)) where
          g : S₊ 11 → S₊ 3 → typ (Ω Z)
          g x y = f (run x (fst d y))
          first : (y : S₊ 3) → g (ptSn 11) y ≡ refl
          first y = cong f (cong (λ z → act z (fst d y)) w ∙ fixed y ∙ sym w) ∙ zero _
          second : (x : S₊ 11) → g x (ptSn 3) ≡ refl
          second x = cong f (cong (run x) (snd d) ∙ cong (t x ,_) (sym (rUnit (a x)))) ∙ zero x
          roots : (x : S₊ 11) (y : S₊ 3) → h (run x (fst d y)) ≡ refl
          roots x y = cong (_∙ sym (g x y))
            (cong f (acts x (fst d y) ∙ cong (run (invSphere x)) (s y))
            ∙ MixedReversal.both Z g first second x y) ∙ rCancel _

          module A = MixedReversal.Extend Z l (fst d) enough (λ x u → h (run x u)) roots
          vertex : W → typ (Ω Z)
          vertex u = h (run (ptSn 11) u)
          extension : (z : typ C) → (z ≡ o) → typ (Ω Z)
          extension (P.inl tt) = vertex
          extension (P.inr y) u = h (y , u)
          extension (P.push x j) u = seam j u
            where
            seam : PathP (λ j → (P.push x j ≡ o) → typ (Ω Z)) vertex (λ v → h (t x , v))
            seam = funExt (λ v → sym (A.constant x v))
              ◁ (λ i v → h (t x , (λ j → P.push x (~ j ∨ i)) ∙ v))
              ▷ funExt (λ v → cong (λ z → h (t x , z)) (sym (lUnit v)))

          done : (z : K) → f (change z) ≡ f z
          done (y , v) = sym (compPathr-cancel (f (y , v)) (f (change (y , v))))
            ∙ cong (_∙ f (y , v)) ((λ i → extension (v i) (λ j → v (i ∨ j)))
                ∙ cong vertex (sym (snd d)) ∙ roots (ptSn 11) (ptSn 3))
            ∙ sym (lUnit _)

      abstract
        agrees : T.∥ ((z : K) → f (change z) ≡ f z) ∥₁
        agrees = T.map2 Extend.done base flip

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module GraphTrace where

-- The first exceptional column of the double suspension graph.
-- Compare the fibre of evaluation with cohomology on the fibre
-- of the double suspension map. Both evaluations below are actual
-- equivalences in the two degrees around that first column.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv

private module RelativeSections where
  -- An element of the relative mapping space is a family of null
  -- homotopies on the fibres. We use loops of this statement and
  -- record the pointwise maps, so the construction commutes with
  -- projections out of a dependent sum.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
  open import Cubical.Foundations.Equiv.Properties using (congEquiv)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoToIsEquiv; invIso)
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat.Base using (ℕ; _+_)
  open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
  open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso; relax→∙Ω-Iso)
  open import Cubical.Homotopy.Connected using (isConnected)
  import ShortSections

  module At {X B : Pointed₀} (f : X →∙ B) (Y : Pointed₀) where
    y = pt Y
    b = pt B
    F : Pointed₀
    F = fiber (fst f) b , (pt X , snd f)
    restriction : (typ B → typ Y) → typ X → typ Y
    restriction v = v ∘ fst f
    R = fiber restriction (λ _ → y)
    r : R
    r = (λ _ → y) , refl
    D : typ B → Type
    D t = Σ[ a ∈ typ Y ] (fiber (fst f) t → a ≡ y)
    d : (t : typ B) → D t
    d _ = y , (λ _ → refl)
    All = (t : typ B) → D t
    S = (t : typ B) → d t ≡ d t
    Here = d b ≡ d b
    Class = F →∙ Ω (Ω Y)

    pack : All → R
    pack v = (λ t → fst (v t)) , funExt λ x → snd (v (fst f x)) (x , refl)

    private
      first : Iso All (Σ[ g ∈ (typ B → typ Y) ] ((t : typ B) → fiber (fst f) t → g t ≡ y))
      Iso.fun first v = (λ t → fst (v t)) , (λ t → snd (v t))
      Iso.inv first (g , p) t = g t , p t
      Iso.sec first _ = refl
      Iso.ret first _ = refl

      at : (g : typ B → typ Y) → ((t : typ B) → fiber (fst f) t → g t ≡ y) ≃
        (restriction g ≡ (λ _ → y))
      at g = isoToEquiv (iso (λ p → funExt (λ x → p (fst f x) (x , refl)))
        go
        sec ret)
        where
        go : (v : restriction g ≡ (λ _ → y)) (t : typ B) (w : fiber (fst f) t) → g t ≡ y
        go v t w = subst (λ u → g u ≡ y) (snd w) (funExt⁻ v (fst w))
        sec : (v : restriction g ≡ (λ _ → y)) → funExt (λ x → go v (fst f x) (x , refl)) ≡ v
        sec v = cong funExt (funExt λ x → transportRefl _)
        ret : (p : (t : typ B) → fiber (fst f) t → g t ≡ y) →
          go (funExt (λ x → p (fst f x) (x , refl))) ≡ p
        ret p = funExt λ t → funExt λ { (x , w) →
          fromPathP (λ i → p (w i) (x , (λ j → w (i ∧ j)))) }

    abstract
      packs : isEquiv pack
      packs = snd (compEquiv (isoToEquiv first) (Σ-cong-equiv-snd at))

    global : S ≃ (r ≡ r)
    global = compEquiv (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)))
      (congEquiv {x = d} {y = d} (pack , packs))

    local : Class ≃ Here
    local = compEquiv (isoToEquiv (invIso (ΩfunExtIso F (Ω Y))))
      (congEquiv (isoToEquiv (invIso (relax→∙Ω-Iso {A = F} {B = Y}))))

    abstract
      evaluate : isConnected 4 (typ B) → (n : ℕ) → isOfHLevel (3 + n) (typ Y) →
        isGroupoid (r ≡ r) → isEquiv (λ (s : S) → s b)
      evaluate c n u h = ShortSections.Over.At.evaluate c b (λ t → d t ≡ d t) (λ _ → refl)
        (isHomogeneousPath _ _) n
        (λ t → isOfHLevelPath (3 + n) (isOfHLevelΣ (3 + n) u
          (λ _ → isOfHLevelΠ (3 + n) (λ _ → isOfHLevelPath (3 + n) u _ _))) _ _)
        (isOfHLevelRespectEquiv 3 (invEquiv global) h)

private module ResidualSections where
  -- The fibre of evaluation on word sections. Its two evaluations at
  -- the distinguished point use the same path, including the endpoint
  -- coherence. The maps are kept pointwise for change of codomain.
  open import Cubical.Foundations.Prelude hiding (J)
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; isoToEquiv; invIso)
  open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel)
  open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ; compPathlEquiv; compPathrEquiv)
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; ΣPathIsoPathΣ)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Connected using (isConnected)
  import WordSections

  module At (B Y : Pointed₀) (c : isConnected 3 (typ B)) (T : Type₀)
    (eval : T → B →∙ Y) where
    module W = WordSections.On B Y c T eval
    open W using (P; D; read; compare; module S)
    b = pt B
    y = pt Y
    L = y ≡ y
    A = (x : typ B) → P x
    E = (x : typ B) → D x
    ev : A → L
    ev s = s b refl
    diagonal : L → A
    diagonal z _ _ = z
    law : (u : A) → diagonal (ev u) ≡ u
    law u i x p = u (p i) (λ j → p (i ∧ j))

    module Over (s : E) where
      u = S.sections s
      z = ev u
      constant : B →∙ Y
      constant = (λ _ → y) , z
      C = fiber compare constant
      R = fiber (ev ∘ S.sections) z
      G = fiber S.sections u
      J = (x : typ B) → fiber (read x) (u x)

      private
        module Row (t : typ B → T) where
          F = fst (compare t)
          a = snd (compare t)
          V = F ≡ (λ _ → y)
          item : V → Type
          item v = PathP (λ i → v i b ≡ y) a z
          actual : V → Type
          actual v = read b (t b , funExt⁻ v b) refl ≡ z
          move : (v : V) → item v ≃ actual v
          move v = compEquiv (pathToEquiv (PathP≡doubleCompPathˡ p a z refl))
            (pathToEquiv (λ i → tail i ≡ z))
            where
            p = funExt⁻ v b
            tail : (sym p ∙∙ a ∙∙ refl) ≡ read b (t b , p) refl
            tail = doubleCompPath≡compPath (sym p) a refl
              ∙ cong (sym p ∙_) (sym (rUnit a) ∙ lUnit a)

        parts : Iso C (Σ[ t ∈ (typ B → T) ] Σ (Row.V t) (Row.item t))
        Iso.fun parts (t , p) = t , Iso.inv ΣPathIsoPathΣ p
        Iso.inv parts (t , a) = t , Iso.fun ΣPathIsoPathΣ a
        Iso.ret parts _ = refl
        Iso.sec parts _ = refl

        join : Iso (Σ[ t ∈ (typ B → T) ] Σ (Row.V t) (Row.actual t)) R
        Iso.fun join (t , v , p) = (λ x → t x , funExt⁻ v x) , p
        Iso.inv join (d , p) = (λ x → fst (d x)) , funExt (λ x → snd (d x)) , p
        Iso.ret join _ = refl
        Iso.sec join _ = refl

        e : isEquiv diagonal
        e = isoToIsEquiv (iso diagonal ev law (λ _ → refl))

        path : (d : E) → (ev (S.sections d) ≡ z) ≃ (S.sections d ≡ u)
        path d = compEquiv (_ , isEquiv→isEmbedding e (ev (S.sections d)) z)
          (compEquiv (compPathlEquiv (sym (law (S.sections d)))) (compPathrEquiv (law u)))

        each : Iso G J
        Iso.fun each (d , p) x = d x , funExt⁻ p x
        Iso.inv each r = (λ x → fst (r x)) , funExt (λ x → snd (r x))
        Iso.sec each _ = refl
        Iso.ret each _ = refl

      evaluated : C ≃ J
      evaluated = compEquiv (isoToEquiv parts)
        (compEquiv (Σ-cong-equiv-snd (λ t → Σ-cong-equiv-snd (Row.move t)))
          (compEquiv (isoToEquiv join)
            (compEquiv (Σ-cong-equiv-snd path) (isoToEquiv each))))

private module SectionLoop where
  -- The fibre of a section is the loop space of the fibre of its
  -- retraction. Keep the underlying function transparent, including the
  -- first projection of its path. This makes later evaluation pointwise.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; invIso)
  open import Cubical.Foundations.Univalence using (ua; uaβ)
  open import Cubical.Data.Sigma using (Σ-contractFstIso; Σ-contractSnd; ΣPathP)

  module At {A B C : Type₀} (f : A → B) (g : B → C) (e : isEquiv (g ∘ f)) (a : A) where
    z : fiber g (g (f a))
    z = f a , refl

    forget : (z ≡ z) → fiber f (f a)
    forget u = a , cong fst u

    private
      U = fiber (g ∘ f) (g (f a))
      P : U → Type₀
      P v = ((f (fst v)) , snd v) ≡ z
      base : isContr U
      base = (a , refl) , isContr→isProp (equiv-proof e (g (f a))) _
      R : fiber f (f a) → I → Type₀
      R w i = g (snd w (~ i)) ≡ g (f a)
      Q : fiber f (f a) → Type₀
      Q w = singlP (R w) refl
      flip : Iso (Σ U P) (Σ (fiber f (f a)) Q)
      Iso.fun flip ((x , q) , p) = (x , cong fst p) , q , λ i → snd (p (~ i))
      Iso.inv flip ((x , p) , q , r) = (x , q) , λ i → p i , r (~ i)
      Iso.sec flip _ = refl
      Iso.ret flip _ = refl

    abstract
      equiv : isEquiv forget
      equiv = snd (compEquiv (isoToEquiv (invIso (Σ-contractFstIso {B = P} base)))
        (compEquiv (isoToEquiv flip) (Σ-contractSnd {B = Q} (λ w → isContrSinglP (R w) refl))))

      homogeneous : isHomogeneous (fiber f (f a) , (a , refl))
      homogeneous = subst isHomogeneous
        (ΣPathP (ua (forget , equiv) , toPathP (uaβ (forget , equiv) refl)))
        (isHomogeneousPath _ _)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; lCancel)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-equiv-snd; _×_)
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
import WordRestriction

import ShortSections

module On (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) where
  S = Susp∙ (typ X)
  R = Susp∙ (typ S)
  B = Ω R
  c₃ = isConnectedSubtr 3 2 c
  c₄ = isConnectedSubtr 4 1 c

  module At (Z : Pointed₀) where
    module A = WordRestriction.On X Z c₃
    open A using (j; module W; restrict; comparison)
    open W using (read; D; P; compare)
    Y = Ω Z
    L = Ω Y
    T = R →∙ Z
    t₀ : T
    t₀ = const∙ _ _
    p = snd (Ω→ t₀)
    s : (x : typ B) → D x
    s _ = t₀ , p

    module I = ResidualSections.At.Over B Y c₃ T Ω→ s
    module H = RelativeSections.At j L
    module Q = SectionLoop.At (read refl) restrict comparison (s refl)
    Component = fiber (read refl) (read refl (s refl))
    C = fiber compare (const∙ _ _)
    Class = H.Class
    private
      zero-path : I.z ≡ refl
      zero-path = cong (sym p ∙_) (sym (lUnit p)) ∙ lCancel p

      change : C ≃ I.C
      change = Σ-cong-equiv-snd λ t → compPathrEquiv (ΣPathP (refl , sym zero-path))

      Ωf : (typ (Ω B) → typ L) → Type
      Ωf u = let z : fiber restrict (restrict u)
                 z = u , refl
             in z ≡ z

      along : (H.r ≡ H.r) ≃ (Q.z ≡ Q.z)
      along = pathToEquiv (cong Ωf (funExt λ _ → sym zero-path))

    view : C ≃ I.J
    view = compEquiv change I.evaluated

    start : C → Component
    start y = fst view y refl

    middle : H.S ≃ Component
    middle = compEquiv H.global (compEquiv along (Q.forget , Q.equiv))

    Witness : C → Class → Type
    Witness y g = Σ[ v ∈ H.S ] (start y ≡ fst middle v) × (v refl ≡ fst H.local g)

    realizes : (y : C) → Σ[ g ∈ Class ] Witness y g
    realizes y = invEq H.local (v refl) , v , sym (secEq middle (start y)) , sym (secEq H.local (v refl))
      where
      v = invEq middle (start y)

    abstract
      readout : (n : ℕ) → isOfHLevel (3 + n) (typ Z) → isGroupoid C →
        isEquiv start
      readout n height small = snd (compEquiv view (_ , test))
        where
        l : ℕ
        l = 3 + n
        y : isOfHLevel l (typ Y)
        y = isOfHLevelPath l height _ _
        vals : isOfHLevel l T
        vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → height))
          (λ _ → isOfHLevelPath l height _ _)
        level : (x : typ B) → isOfHLevel l (fiber (read x) (read x (s x)))
        level x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
          λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
        test : isEquiv (λ (a : I.J) → a refl)
        test = ShortSections.Over.At.evaluate c₄ refl
          (λ x → fiber (read x) (read x (s x))) (λ x → s x , refl) Q.homogeneous n level
          (isOfHLevelRespectEquiv 3 view small)

      observed : (n : ℕ) → isOfHLevel (3 + n) (typ Z) → isGroupoid C →
        isEquiv (λ (v : H.S) → v refl)
      observed n h u = H.evaluate (isConnectedPath 4 c _ _) n
        (isOfHLevelPath (3 + n) (isOfHLevelPath (3 + n) h _ _) _ _)
        (isOfHLevelRespectEquiv 3 (invEquiv (compEquiv along (Q.forget , Q.equiv)))
          (isOfHLevelRespectEquiv 3 (start , readout n h u) u))

    module Bounded (n : ℕ) (h : isOfHLevel (3 + n) (typ Z)) (u : isGroupoid C) where
      equiv : C ≃ Class
      equiv = compEquiv (start , readout n h u) (compEquiv (invEquiv middle)
        (compEquiv ((λ v → v refl) , observed n h u) (invEquiv H.local)))

      abstract
        value : (y : C) (g : Class) → Witness y g → fst equiv y ≡ g
        value y g (v , p , q) = cong (invEq H.local)
          (cong (λ w → w refl) (cong (invEq middle) p ∙ retEq middle v) ∙ q)
          ∙ retEq H.local g

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SecondGraphRange where

-- The second graph column beyond bottom-sphere connectivity.
-- Use a symmetric orbit on S⁴ and a mod-p acyclic fibre on S³.
module SecondSectionRange where

  -- The two restriction steps for the graph in height eight.
  -- The upper step uses the symmetric second difference over S⁴.
  -- The lower step uses mod-p acyclicity of the fibre over S³.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; invIso)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Functions.Surjection using (isSurjection)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; isComm∙)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
  open import ColumnShift using (Connected)
  open import GraphEdge using (along; onto)
  open import LoopDetection using (Mod)
  open import SectionHeight using (height)
  import LoopOrbitSections
  open LoopOrbitSections.SymmetricOrbit using (Halves)
  open import PrimeSectionRestriction using (Exponent)
  import PrimeSectionRestriction
  import LoopOrbitSections

  module At (B D : Pointed₀)
      (u : S₊∙ 4 →∙ B) (v : S₊∙ 3 →∙ D)
      (c : isConnected 4 (typ B)) (d : isConnected 4 (typ D))
      (f : isConnectedFun 8 (fst u)) (g : isConnectedFun 6 (fst v))
      (P : typ B → Type) (s : (x : typ B) → P x)
      (Q : typ D → Type) (t : (x : typ D) → Q x)
      (q : isHomogeneous (Q (pt D) , t (pt D)))
      (e : ((x : typ D) → Q x) ≃ (s (pt B) ≡ s (pt B)))
      (n : ℕ) (a : (x : typ B) → isOfHLevel (8 + n) (s x ≡ s x))
      (b : (x : typ D) → isOfHLevel (8 + n) (Q x))
      (h : isOfHLevel 8 (s ≡ s))
      (comm : isComm∙ B) (inner : isComm∙ (P (pt B) , s (pt B)))
      (half : Halves (P (pt B) , s (pt B))) where
    private
      family : typ B → Pointed₀
      family x = P x , s x
      R : typ B → Type
      R x = s x ≡ s x
      All : Pointed₀
      All = ((x : typ B) → R x) , λ _ → refl
      pack : (s ≡ s) ≃ typ All
      pack = isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))
      path : Ω (_ , s) ≡ All
      path = ua∙ pack refl
      at : ((x : S₊ 3) → Q (fst v x)) → Q (fst v (pt (S₊∙ 3)))
      at z = z (pt (S₊∙ 3))
      F : Pointed₀
      F = fiber (fst v) (pt D) , pt (S₊∙ 3) , snd v

      abstract
        top : (x : typ B) → isOfHLevel 8 (R x)
        top = height 4 (pt B) R (λ _ → refl) c (isHomogeneousPath _ _) n a
          (isOfHLevelRespectEquiv 8 pack h)

        bottom : isOfHLevel 8 (Q (pt D))
        bottom = height 4 (pt D) Q t d q n b (isOfHLevelRespectEquiv 8 (invEquiv e) (top (pt B))) (pt D)

        upper : Connected (s ≡ s) → Connected (typ ((Ω^ 4) (_ , s))) → Connected (R (pt B))
        upper i j = subst (λ y → Connected (R y)) (snd u)
          (LoopOrbitSections.Along.Loops.With.connected (fst u) f family
            (subst (λ y → isComm∙ (typ B , y)) (sym (snd u)) comm)
            (subst (isComm∙ ∘ family) (sym (snd u)) inner)
            (subst (Halves ∘ family) (sym (snd u)) half) top (along pack i)
            (along (isoToEquiv (invIso (IsoSphereMapΩ {A = All} 3)))
              (subst (λ W → Connected (typ ((Ω^ 3) W))) path j)))

    abstract
      conclude : Connected (s ≡ s) → Connected (typ ((Ω^ 4) (_ , s))) →
        (p : ℕ) → Mod p F 7 → Exponent p (Q (pt D) , t (pt D)) →
        isSurjection at → Connected (Q (pt D))
      conclude i j p m r o = subst (λ y → Connected (Q y)) (snd v)
        (onto at o (along (_ , PrimeSectionRestriction.Along.With.equiv v g (isConnectedSubtr 2 2 d)
          p Q t bottom q r m) (along (invEquiv e) (upper i j))))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso; isComm∙; EH)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import ColumnShift using (Connected)
open import LoopDetection using (Killed; Mod)
open import CoprimeLoops using (Cancel)
import GraphTrace
import GraphEdge
import LoopOrbitSections
open LoopOrbitSections.Family using (Double)
open LoopOrbitSections.SymmetricOrbit using (Halves)
open import PrimeSectionRestriction using (Exponent)
import FibreTranslation

X = S₊∙ 3
S = S₊∙ 4
R = S₊∙ 5
B = Ω R
D = Ω B
u = toSuspPointed S
c = isConnectedPath 5 (sphereConnected 5) (pt R) (pt R)
module G = GraphTrace.On X c

module At (Z : Pointed₀) (n : ℕ) (h : isOfHLevel (9 + n) (typ Z)) where
  module A = G.At Z
  open A using (C; Y; L; view; middle; module H)
  open A.A using (j)
  open A.A.W using (read)
  V = (H.F →∙ Ω (Ω (Ω L)) ∙)
  M = (H.F →∙ Ω (Ω L) ∙)
  private
    P : typ B → Type
    P x = fiber (read x) (read x (A.s x))
    E : Type → Type
    E W = let b : Σ[ a ∈ typ L ] (W → a ≡ pt L)
              b = pt L , (λ _ → refl)
          in typ ((Ω^ 2) (_ , b))
    Q : typ D → Type
    Q x = E (fiber (fst j) x)
    t : (x : typ D) → Q x
    t _ = refl
    T = (x : typ D) → Q x
    W : Pointed₀
    W = H.Here , refl

    abstract
      first : isConnectedFun 8 (fst u)
      first = isConnectedσ 3 {A = S} (sphereConnected 4)

      second : isConnectedFun 6 (fst j)
      second = isConnectedComp _ _ 6
        (isConnectedΩ→ 6 u (isConnectedFunSubtr 7 1 _ (isConnectedσ 3 {A = S} (sphereConnected 4))))
        (isConnectedσ 2 {A = X} (sphereConnected 3))

      here : M ≡ W
      here = ua∙ {A = M} {B = H.Here , fst H.local (pt M)} H.local refl ∙ isHomogeneousPath _ _ refl

      base : V ≡ Ω W
      base = sym (ua∙ {A = Ω M} {B = V} (isoToEquiv (ΩfunExtIso H.F (Ω (Ω L)))) refl)
        ∙ cong Ω here

      bound : (x : typ B) → isOfHLevel (9 + n) (P x)
      bound x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
        λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
        where
        l : ℕ
        l = 9 + n
        y : isOfHLevel l (typ Y)
        y = isOfHLevelPath l h (pt Z) (pt Z)
        vals : isOfHLevel l A.T
        vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → h))
          (λ _ → isOfHLevelPath l h _ _)

      below : (x : typ D) → isOfHLevel (8 + n) (Q x)
      below x = isOfHLevelPath l (isOfHLevelΣ l y (λ _ → isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _))) (H.d x) (H.d x) refl refl
        where
        l : ℕ
        l = 9 + n
        y : isOfHLevel l (typ L)
        y = isOfHLevelPath l (isOfHLevelPath l h _ _) _ _

    module Under (w : C) where
      s = fst view w
      z : H.S
      z _ = refl
      abstract
        section : (w ≡ w) ≃ (s ≡ s)
        section = congEquiv view
        bridge : T ≃ (s refl ≡ s refl)
        bridge = compEquiv (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)))
          (compEquiv (congEquiv {x = z} {y = z} middle)
            (pathToEquiv λ i → typ (Ω (rotate i))))
          where
          rotate : Path Pointed₀ (A.Component , fst middle z) (A.Component , s refl)
          rotate = sym (A.Q.homogeneous _) ∙ A.Q.homogeneous _

      module Parts = LoopOrbitSections.Family.At {B = D} (isConnectedSubtr 2 2 (isConnectedPath 4 c _ _))
        (λ x → H.D x , H.d x)

      abstract
        path : Path Pointed₀ (C , w) (_ , s)
        path = ua∙ view refl

        inner : Parts.S ≡ (A.Component , s refl)
        inner = ua∙ {A = Parts.S} {B = (A.Component , fst middle z)} middle refl
          ∙ sym (A.Q.homogeneous _) ∙ A.Q.homogeneous _

        comm : isComm∙ (A.Component , s refl)
        comm = subst isComm∙ inner Parts.comm

        half : Double M → Halves (A.Component , s refl)
        half h₂ = subst Halves inner (Parts.half (subst Double here h₂))

      module Test = SecondSectionRange.At B D u j G.c₄ (isConnectedPath 4 c _ _) first second
        P s Q t (isHomogeneousPath _ _) bridge n (λ x → bound x _ _) below
  module With (k : ℕ) (xh : isHomogeneous X) (period : Killed k (π'Gr 2 (X →∙ D ∙))) where
    private
      module F = FibreTranslation.On 1 k {Y = D} xh (isHomogeneousPath _ _) (fst j)
      gate : Cancel k 1 V → (z : Q F.y₀) → Cancel k 1 (Q F.y₀ , z)
      gate e z = subst (Cancel k 1) (base
        ∙ cong {B = λ _ → Pointed₀} (λ x → Q x , t x) (sym (snd j)) ∙ isHomogeneousPath _ _ z) e

    abstract
      conclude : (w : C) → Connected (w ≡ w) → isOfHLevel 8 (w ≡ w)
        → Connected (typ ((Ω^ 4) (C , w))) → Cancel k 1 V
        → Double M → (p : ℕ) → Mod p H.F 7 → Exponent p V → Connected (typ V)
      conclude w i a r e h₂ p m q = subst (λ Z → Connected (typ Z)) (sym base)
        (Under.Test.conclude w (isOfHLevelRespectEquiv 8 (Under.section w) a)
          (EH {A = R} 0) (Under.comm w) (Under.half w h₂)
          (GraphEdge.along (Under.section w) i)
          (subst (λ Z → Connected (typ ((Ω^ 4) Z))) (Under.path w) r)
          p m (subst (Exponent p) base q)
          (λ z → F.extend period E z (gate e z)))

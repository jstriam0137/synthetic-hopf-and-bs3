{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ExtendedGraphRange where

-- The first graph column beyond bottom-sphere connectivity.
-- The fifth homotopy group of the fibre controls restriction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels

private module ExtendedSectionRange where
  -- Restriction over S⁴ uses connectivity. Over S³ we also
  -- require cancellation of the first possible obstruction.

  private module ConnectedSphereSections where
    -- The last loop space of the second fibre is connected.
    -- At height seven its sections over S³ are then connected,
    -- so evaluation over S⁴ has connected fibre.
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Univalence using (pathToEquiv)
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; iso)
    open import Cubical.Functions.Surjection using (isSurjection)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; sphereConnected)
    open import Cubical.HITs.Susp using (north)
    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
    open import ColumnShift using (Connected; by-equiv)
    open import FiniteSurjections using (Covered; via)
    import Cubical.HITs.SetTruncation as ST
    import SuspensionSections
    import ConnectedEvaluation as Eval
    open import ColumnShift using (Connected)
    open import GraphEdge using (along)

    module At (P : S₊ 4 → Type) (s : (x : S₊ 4) → P x)
              (Q : S₊ 3 → Type) (t : (x : S₊ 3) → Q x) where
      S = (x : S₊ 4) → P x
      T = (x : S₊ 3) → Q x
      a : S → P north
      a u = u north
      b : T → Q north
      b v = v north
      W : S₊ 3 → Type
      W x = typ ((Ω^ 3) (Q x , t x))
      private
        sections : Iso (typ ((Ω^ 3) (T , t))) ((x : S₊ 3) → W x)
        Iso.fun sections p x i j k = p i j k x
        Iso.inv sections q i j k x = q x i j k
        Iso.sec sections _ = refl
        Iso.ret sections _ = refl

        e : ((x : S₊ 3) → W x) → W north
        e v = v north

      module With (m : T ≃ (a s ≡ a s)) (h : (x : S₊ 3) → isOfHLevel 7 (Q x)) where
        private
          point : (T , t) ≡ Ω (P north , a s)
          point = ua∙ {A = T , t} {B = (a s ≡ a s) , fst m t} m refl ∙ isHomogeneousPath _ _ refl

          outer : fiber a (a s) ≃ ((x : S₊ 3) → W x)
          outer = compEquiv (SuspensionSections.sphere 2 P s)
            (compEquiv (pathToEquiv λ i → typ ((Ω^ 3) (point (~ i)))) (isoToEquiv sections))

          w : (x : S₊ 3) → W x
          w _ = refl

          abstract
            end : isContr (fiber e (e w))
            end = isOfHLevelRespectEquiv 0 (invEquiv (SuspensionSections.sphere 1 W w))
              (refl , h north _ _ _ _ _ _ _ _ _ _ _ _ refl)

        abstract
          conclude : Connected (s ≡ s) → Connected (W north) → isSurjection b → Connected (Q north)
          conclude l r onto = Eval.At.base b t onto (along (invEquiv m)
            (Eval.At.loops a s l (along (invEquiv outer) (Eval.At.total e w r
              (ST.∣ fst end ∣₂ , ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
                (λ v → cong ST.∣_∣₂ (snd end v)))))))

  private module CoprimeRestriction where
    -- Raise the usual connectivity range for restriction by one
    -- level when the first possible obstruction is killed by k
    -- in the fibre, and k acts injectively in the target.

    open import Cubical.Foundations.Pointed.Homogeneous
    import Cubical.HITs.Truncation as T
    open import Cubical.Homotopy.Connected
    open import LoopDetection using (Killed)
    open import CoprimeLoops using (Cancel)

    private module FirstGroupCancellation where
      -- A map out of an n-connected type into an (n+1)-type is
      -- constant if the two first homotopy groups have coprime torsion.
      open import Cubical.Foundations.GroupoidLaws
      open import Cubical.Foundations.Equiv using (invEq; invEquiv; retEq)
      open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
      open import Cubical.Data.Int.Base using (pos)
      import Cubical.HITs.PropositionalTruncation as P
      import Cubical.HITs.SetTruncation as S
      open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
      open import Cubical.Homotopy.Group.Base using (πGr; π'Gr; π'Gr≅πGr; GrIso-πΩ-π)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.MorphismProperties
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
      open import ThreeByThree using (send; Period)
      import LoopFullyFaithful
      open IsGroupHom

      module At (k : ℕ) where
        Detect : Group₀ → Type
        Detect G = (x : fst G) → Period k G x → x ≡ GroupStr.1g (snd G)

        private
          abstract
            backwards : {A B : Group₀} → GroupEquiv A B → Detect B → Detect A
            backwards e d x p = sym (retEq (fst e) x) ∙ cong (invEq (fst e))
              (d _ (send {n = k} (GroupEquiv→GroupHom e) x p) ∙ sym (pres1 (snd e)))
              ∙ retEq (fst e) _

            forward : {A B : Group₀} → GroupEquiv A B → Killed k A → Killed k B
            forward e p x = subst (Period k _) (Cubical.Foundations.Equiv.secEq (fst e) x)
              (send {n = k} (GroupEquiv→GroupHom e) _ (p (invEq (fst e) x)))

          module Initial (X Y : Pointed₀) (c : isConnected 2 (typ X))
            (h : isGroupoid (typ Y)) (y : isHomogeneous Y)
            (u : Killed k (πGr 0 X)) (d : Detect (πGr 0 Y)) (f : X →∙ Y) where
            a = pt X
            g = fst f
            V : Pointed₀
            V = typ Y , g a
            p : GroupHom (πGr 0 X) (πGr 0 V)
            fst p = S.map (cong g)
            snd p = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit) λ l r →
              cong S.∣_∣₂ (cong-∙ g l r))

            abstract
              trivial : (l : a ≡ a) → cong g l ≡ refl
              trivial l = cong (S.rec (h _ _) (λ z → z))
                (subst (λ W → Detect (πGr 0 W)) (y (g a)) d _ (send {n = k} p S.∣ l ∣₂ (u _)))

              unique : {x : typ X} (l r : a ≡ x) → cong g l ≡ cong g r
              unique l r = rUnit _ ∙ cong (cong g l ∙_) (sym (lCancel (cong g r)))
                ∙ assoc _ _ _ ∙ cong (_∙ cong g r) (sym (cong-∙ g l (sym r)) ∙ trivial (l ∙ sym r))
                ∙ sym (lUnit _)

              constant : const∙ X Y ≡ f
              constant = →∙Homogeneous≡ y (funExt λ x → sym (snd f) ∙
                P.rec→Set (h _ _) (cong g) unique (invEq T.propTrunc≃Trunc1 (fst (isConnectedPath 1 c a x))))

          abstract
            induct : (n : ℕ) (X Y : Pointed₀) → isConnected (2 + n) (typ X) →
              isOfHLevel (3 + n) (typ Y) → isHomogeneous Y → Killed k (πGr n X) →
              Detect (πGr n Y) → isContr (X →∙ Y)
            induct zero X Y c h y u d = const∙ X Y , Initial.constant X Y c h y u d
            induct (suc n) X Y c h y u d = isOfHLevelRespectEquiv 0
              (invEquiv (Ω→ , LoopFullyFaithful.For.loop n X c (4 + n) Y (n , gap) h))
              (induct n (Ω X) (Ω Y) (isConnectedPath (2 + n) c _ _) (h _ _) (isHomogeneousPath _ _)
                (forward (invGroupEquiv (GroupIso→GroupEquiv (GrIso-πΩ-π {A = X} n))) u)
                (backwards (GroupIso→GroupEquiv (GrIso-πΩ-π {A = Y} n)) d))
              where
              gap : n + (4 + n) ≡ 2 + (suc n + suc n)
              gap = Cubical.Data.Nat.+-comm n (4 + n) ∙ cong (λ z → 3 + z)
                (sym (Cubical.Data.Nat.+-suc n n))

        abstract
          maps : (n : ℕ) (X Y : Pointed₀) → isConnected (2 + n) (typ X) →
            isOfHLevel (3 + n) (typ Y) → isHomogeneous Y → Killed k (π'Gr n X) →
            Cancel k n Y → isContr (X →∙ Y)
          maps n X Y c h y u d = induct n X Y c h y
            (forward (GroupIso→GroupEquiv (π'Gr≅πGr n X)) u)
            (backwards (invGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr n Y))) d)

    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Homotopy.Group.Base using (π'Gr)

    module Along (k n : ℕ) {A B : Type} (f : A → B) (a : A)
      (u : isConnectedFun (2 + n) f) (c : isConnected 2 B)
      (p : Killed k (π'Gr n (fiber f (f a) , (a , refl))))
      (Q : B → Type) (q : (b : B) → Q b)
      (h : (b : B) → isOfHLevel (3 + n) (Q b))
      (hom : isHomogeneous (Q (f a) , q (f a))) (d : Cancel k n (Q (f a) , q (f a))) where
      private
        diag : (b : B) → Q b → fiber f b → Q b
        diag _ v _ = v

        abstract
          local : (y : Q (f a)) → isContr ((fiber f (f a) , (a , refl)) →∙ (Q (f a) , y))
          local y = subst (λ Z → isContr ((fiber f (f a) , (a , refl)) →∙ Z)) (hom y)
            (FirstGroupCancellation.At.maps k n _ _ (u (f a)) (h (f a)) hom p d)

          first : isEquiv (diag (f a))
          first = isoToIsEquiv (iso (diag (f a)) (λ v → v (a , refl))
            (λ v → cong fst (isContr→isProp (local (v (a , refl)))
              (const∙ _ _) (v , refl))) (λ _ → refl))

          each : (b : B) → isEquiv (diag b)
          each b = T.rec (isPropIsEquiv _) (λ t → subst (λ z → isEquiv (diag z)) t first)
            (fst (isConnectedPath 1 c (f a) b))

        e : (b : B) → Q b ≃ (fiber f b → Q b)
        e b = diag b , each b
        pull : ((b : B) → Q b) → (x : A) → Q (f x)
        pull t x = t (f x)
        read : ((x : A) → Q (f x)) → (b : B) → fiber f b → Q b
        read t b (x , r) = subst Q r (t x)
        back : ((x : A) → Q (f x)) → (b : B) → Q b
        back t b = invEq (e b) (read t b)

      abstract
        equiv : isEquiv pull
        equiv = isoToIsEquiv (iso pull back
          (λ t → funExt λ x → funExt⁻ (secEq (e (f x)) (read t (f x))) (x , refl) ∙ substRefl {B = Q} (t x))
          (λ t → funExt λ b → cong (invEq (e b)) (funExt λ { (x , r) → fromPathP (cong t r) })
            ∙ retEq (e b) (t b)))

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Univalence using (pathToEquiv)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Functions.Surjection using (isSurjection)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.Truncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
  open import Cubical.Homotopy.Connected
  open import ColumnShift using (Connected; by-equiv)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import CoprimeLoops using (Cancel)
  open import LoopDetection using (Killed)

  open import SectionHeight using (height)

  module At (B D : Pointed₀)
      (u : S₊∙ 4 →∙ B) (v : S₊∙ 3 →∙ D)
      (c : isConnected 4 (typ B)) (d : isConnected 4 (typ D))
      (f : isConnectedFun 7 (fst u)) (g : isConnectedFun 6 (fst v))
      (P : typ B → Type) (s : (x : typ B) → P x)
      (Q : typ D → Type) (t : (x : typ D) → Q x)
      (q : isHomogeneous (Q (pt D) , t (pt D)))
      (e : ((x : typ D) → Q x) ≃ (s (pt B) ≡ s (pt B)))
      (n : ℕ) (a : (x : typ B) → isOfHLevel (7 + n) (s x ≡ s x))
      (b : (x : typ D) → isOfHLevel (7 + n) (Q x))
      (h : isOfHLevel 7 (s ≡ s))
      (k : ℕ) (u₀ : Killed k (π'Gr 4 (fiber (fst v) (fst v (pt (S₊∙ 3))) , pt (S₊∙ 3) , refl)))
      (d₀ : Cancel k 4 (Q (pt D) , t (pt D))) where
    module A = ConnectedSphereSections.At (P ∘ fst u) (s ∘ fst u) (Q ∘ fst v) (t ∘ fst v)
    private
      R : typ B → Type
      R x = s x ≡ s x
      pack : (s ≡ s) ≃ ((x : typ B) → R x)
      pack = isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))

      abstract
        top : (x : typ B) → isOfHLevel 7 (R x)
        top = height 3 (pt B) R (λ _ → refl) c (isHomogeneousPath _ _) n a
          (isOfHLevelRespectEquiv 7 pack h)

        bottom : (x : typ D) → isOfHLevel 7 (Q x)
        bottom = height 3 (pt D) Q t d q n b (isOfHLevelRespectEquiv 7 (invEquiv e) (top (pt B)))

        middle : A.T ≃ (s (fst u (pt (S₊∙ 4))) ≡ s (fst u (pt (S₊∙ 4))))
        middle = compEquiv (invEquiv (_ , CoprimeRestriction.Along.equiv k 4 (fst v) (pt (S₊∙ 3)) g
          (isConnectedSubtr 2 2 d) u₀ Q t bottom
          (subst (λ x → isHomogeneous (Q x , t x)) (sym (snd v)) q)
          (subst (λ x → Cancel k 4 (Q x , t x)) (sym (snd v)) d₀))) (compEquiv e (pathToEquiv (cong R (sym (snd u)))))

        upper : (s ≡ s) ≃ ((s ∘ fst u) ≡ (s ∘ fst u))
        upper = compEquiv pack (compEquiv
          (_ , elim.isEquivPrecompose (fst u) 7 (λ x → R x , top x) f)
          (isoToEquiv (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl))))

    abstract
      conclude : Connected (s ≡ s) → Connected (typ ((Ω^ 3) (Q (pt D) , t (pt D))))
        → isSurjection A.b → Connected (Q (pt D))
      conclude i j k = subst (λ x → Connected (Q x)) (snd v)
        (A.With.conclude middle (bottom ∘ fst v)
          (isOfHLevelRespectEquiv 0 (ST.map _ , by-equiv _ (snd upper)) i)
          (subst (λ x → Connected (typ ((Ω^ 3) (Q x , t x)))) (sym (snd v)) j) k)

open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import ColumnShift using (Connected)
open import LoopDetection using (Killed)
open import CoprimeLoops using (Cancel)
open import FiniteSurjections using (Covered)
import GraphTrace
import GraphEdge

import FibreTranslation

X = S₊∙ 3
S = S₊∙ 4
R = S₊∙ 5
B = Ω R
D = Ω B
u = toSuspPointed S
c = isConnectedPath 5 (sphereConnected 5) (pt R) (pt R)
private module G = GraphTrace.On X c

module At (Z : Pointed₀) (n : ℕ) (h : isOfHLevel (8 + n) (typ Z)) where
  module A = G.At Z
  open A using (C; Y; L; view; middle; module H)
  open A.A using (j)
  open A.A.W using (read)
  V = (H.F →∙ Ω (Ω (Ω L)) ∙)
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
    M = (H.F →∙ Ω (Ω L) ∙)

    abstract
      first : isConnectedFun 7 (fst u)
      first = isConnectedFunSubtr 7 1 _ (isConnectedσ 3 {A = S} (sphereConnected 4))

      second : isConnectedFun 6 (fst j)
      second = isConnectedComp _ _ 6
        (isConnectedΩ→ 6 u (isConnectedFunSubtr 7 1 _ (isConnectedσ 3 {A = S} (sphereConnected 4))))
        (isConnectedσ 2 {A = X} (sphereConnected 3))

      here : M ≡ W
      here = ua∙ {A = M} {B = H.Here , fst H.local (pt M)} H.local refl ∙ isHomogeneousPath _ _ refl

      base : V ≡ Ω W
      base = sym (ua∙ {A = Ω M} {B = V} (isoToEquiv (ΩfunExtIso H.F (Ω (Ω L)))) refl)
        ∙ cong Ω here

      bound : (x : typ B) → isOfHLevel (8 + n) (P x)
      bound x = isOfHLevelΣ l (isOfHLevelΣ l vals (λ _ → isOfHLevelPath l y _ _))
        λ _ → isOfHLevelPath l (isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _)) _ _
        where
        l : ℕ
        l = 8 + n
        y : isOfHLevel l (typ Y)
        y = isOfHLevelPath l h (pt Z) (pt Z)
        vals : isOfHLevel l A.T
        vals = isOfHLevelΣ l (isOfHLevelΠ l (λ _ → h))
          (λ _ → isOfHLevelPath l h _ _)

      below : (x : typ D) → isOfHLevel (7 + n) (Q x)
      below x = isOfHLevelPath l (isOfHLevelΣ l y (λ _ → isOfHLevelΠ l (λ _ → isOfHLevelPath l y _ _))) (H.d x) (H.d x) refl refl
        where
        l : ℕ
        l = 8 + n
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

      module Test = ExtendedSectionRange.At B D u j G.c₄ (isConnectedPath 4 c _ _) first second
        P s Q t (isHomogeneousPath _ _) bridge n (λ x → bound x _ _) below

  module With (k : ℕ) (xh : isHomogeneous X) (period : Killed k (π'Gr 2 (X →∙ D ∙))) where
    private
      module F = FibreTranslation.On 1 k {Y = D} xh (isHomogeneousPath _ _) (fst j)
      gate : Cancel k 1 V → (z : Q F.y₀) → Cancel k 1 (Q F.y₀ , z)
      gate e z = subst (Cancel k 1) (base
        ∙ cong {B = λ _ → Pointed₀} (λ x → Q x , t x) (sym (snd j)) ∙ isHomogeneousPath _ _ z) e

    abstract
      conclude : (w : C) → Connected (w ≡ w) → isOfHLevel 7 (w ≡ w)
        → Cancel k 1 V → (m : ℕ) → Killed m (π'Gr 4 H.F) → Cancel m 4 V
        → Connected (typ ((Ω^ 3) V))
        → Connected (typ V)
      conclude w i a e m p q r = subst (λ Z → Connected (typ Z)) (sym base)
        (Under.Test.conclude w (isOfHLevelRespectEquiv 7 (Under.section w) a) m
          (transport (λ i → Killed m (π'Gr 4
            (fiber (fst j) (snd j (~ i)) , pt X , λ l → snd j ((~ i) ∧ l)))) p)
          (subst (Cancel m 4) base q)
          (GraphEdge.along (Under.section w) i)
          (subst (λ Z → Connected (typ ((Ω^ 3) Z))) base r)
          (λ z → F.extend period E z (gate e z)))

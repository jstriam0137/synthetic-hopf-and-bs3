{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MeridianRim where

-- The functorial Whitehead lift is as connected on homotopy
-- groups as the James rim whenever the square has infinite order.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected

private module MeridianStage where
  -- Compare the first James attachment with the fibre of merid.
  -- The resulting rim carries the Whitehead square in every dimension.

  open import Cubical.HITs.Susp using (merid)
  import MeridianFibre

  private module MeridianComparison where
    -- A connected comparison of the two targets induces one on
    -- fibres, with a loss of one degree. The projection is unchanged.
    open import Cubical.Foundations.Path using (compPathl-isEquiv; compPathr-isEquiv)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Nat.Base using (ℕ; suc)

    module Over {D : Pointed₀} (J : Pointed₀) (i : D →∙ J) where
      open MeridianFibre.At D
      source = fiber (fst i) (pt J)

      module With (read : typ J → M) (start : (x : typ D) → merid x ≡ read (fst i x))
        (end : read (pt J) ≡ r) where
        pass : (x : typ D) → fst i x ≡ pt J → merid x ≡ r
        pass x p = start x ∙ cong read p ∙ end
        total : source → typ F
        total (x , p) = x , pass x p

        abstract
          connected : (n : ℕ) → isConnectedFun (suc n) read → isConnectedFun n total
          connected n high = FunConnected→TotalFunConnected pass n λ x →
            isConnectedComp _ _ n (isEquiv→isConnected _ (compPathl-isEquiv (start x)) n)
              (isConnectedComp _ _ n (isEquiv→isConnected _ (compPathr-isEquiv end) n)
                (isConnectedCong n read high))

  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Foundations.Path using (compPathr-isEquiv; compPathr-cancel)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Sn.Properties using (sphereConnected)
  open import Cubical.Homotopy.Freudenthal using (isConnectedMerid)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  import StemSeven.JamesStage as Stage

  module At (a : ℕ) where
    module J = Stage.At a
    open J using (d; s; t; X; stage; bottom)
    module P = MeridianFibre.At X

    private
      two : isConnected 2 (fst X)
      two = isConnectedSubtr 2 (suc a) (subst (λ h → isConnected h (fst X))
        (+-comm 2 (suc a)) (sphereConnected d))
      module Read = J.J₂.LoopComparison d (sphereConnected d) two

      read : typ stage → P.M
      read x = fst J.read x ∙ P.r

      abstract
        start : (x : typ X) → merid x ≡ read (fst bottom x)
        start x = sym (compPathr-cancel P.r (merid x))
          ∙ cong (_∙ P.r) (sym (Read.bottom-is-suspension-unit x))

        end : read (pt stage) ≡ P.r
        end = cong (_∙ P.r) (snd J.read) ∙ sym (lUnit P.r)

        high : isConnectedFun (suc t) read
        high = isConnectedComp _ _ (suc t) (isEquiv→isConnected _ (compPathr-isEquiv P.r) _)
          (isConnectedFun≤ (suc t) (3 · d) (fst J.read) (1 , solveℕ!) J.read-connected)

      module Lifted = MeridianComparison.Over.With stage bottom read start end

    rim : typ (S₊∙ s) → typ P.F
    rim z = Lifted.total (fst J.rim z)

    abstract
      connected : isConnectedFun t rim
      connected = isConnectedComp _ _ _ (Lifted.connected t high) J.rim-connected

      simple : isConnected 3 (typ P.F)
      simple = isConnectedSubtr 3 1 (isConnectedMerid 1 {A = X}
        (isConnectedSubtr 3 a (subst (λ h → isConnected h (fst X))
          (+-comm 3 a) (sphereConnected d))) P.r)

      based : (v : typ P.F) → T.∥ pt P.F ≡ v ∥₁
      based v = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1 (isConnectedSubtr 2 1 simple) (pt P.F) v))

private module ProjectedSphere where
  -- A spherical approximation is determined on its bottom class by
  -- projecting to an infinite class. Any lift has the same injectivity
  -- range, even if the lift was chosen only for its naturality.
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open ST using (∣_∣₂)

  abstract
    same : {X Y : Pointed₀} → isConnected 3 (typ Y) →
      (f g : X →∙ Y) → fst f ≡ fst g → ∣ f ∣₂ ≡ ∣ g ∣₂
    same {X} {Y} c f g p = Tr.rec (ST.squash₂ _ _) (λ q → cong ∣_∣₂ (ΣPathP (p , q)))
      (fst (isConnectedPathP 1 {A = λ i → p i (pt X) ≡ pt Y}
        (isConnectedPath 2 c (fst g (pt X)) (pt Y)) (snd f) (snd g)))

  module At {F X : Pointed₀} {s : ℕ} (p : F →∙ X) (w : S₊∙ (suc s) →∙ X)
    (u : S₊∙ (suc s) →∙ F) (live : isInjective (π'∘∙Hom s w))
    (hit : ∣ p ∘∙ u ∣₂ ≡ ∣ w ∣₂) where
    module Via (v : S₊∙ (suc s) →∙ F) (projects : ∣ p ∘∙ v ∣₂ ≡ ∣ w ∣₂)
      (onto : isSurjective (π'∘∙Hom s v)) where
      private
        a = π'∘∙Hom s v
        b = π'∘∙Hom s w
        i = π'∘∙Hom s p
        self = idfun∙ (S₊∙ (suc s))
        abstract
          square : (z : π' (suc s) (S₊∙ (suc s))) → fst i (fst a z) ≡ fst b z
          square = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
            cong ∣_∣₂ (sym (∘∙-assoc p v z)) ∙ cong (ST.map (_∘∙ z)) projects

      abstract
        unique : ∣ u ∣₂ ≡ ∣ v ∣₂
        unique = T.rec (ST.squash₂ _ _) (λ { (z , e) →
          sym e ∙ cong (fst a) (isInjective→isMono b live {z} {∣ self ∣₂}
            (sym (square z) ∙ cong (fst i) e ∙ hit ∙ cong ∣_∣₂ (sym (∘∙-idˡ w))))
            ∙ cong ∣_∣₂ (∘∙-idˡ v) }) (onto ∣ u ∣₂)

        transfer : (m : ℕ) → isInjective (π'∘∙Hom m v) → isInjective (π'∘∙Hom m u)
        transfer m inj = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ z e →
          inj ∣ z ∣₂ (cong (ST.map (_∘∙ z)) (sym unique) ∙ e)

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join; inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
import MeridianWhitehead

open ST using (∣_∣₂)

module At (a : ℕ) where
  module A = MeridianStage.At (suc a)
  open A using (module J; module P)
  m = suc (suc a)
  k = m + m
  module B = MeridianWhitehead.At (S₊∙ m)
  pre = [_∣_]-pre {n = m} {m = m} (idfun∙ J.X) (idfun∙ J.X)
  W = [ idfun∙ J.X ∣ idfun∙ J.X ]
  u : S₊∙ (suc k) →∙ P.F
  u = B.rim ∘ sphere→Join m m , refl

  private
    abstract
      simple : isConnected 3 (typ J.X)
      simple = isConnectedSubtr 3 (suc a) (subst (λ z → isConnected z (typ J.X))
        (+-comm 3 (suc a)) (sphereConnected J.d))

      agree : (z : join (S₊ m) (S₊ m)) → B.white z ≡ fst pre z
      agree (inl x) = refl
      agree (inr y) = refl
      agree (push x y i) = refl

      hit : ∣ P.project ∘∙ u ∣₂ ≡ ∣ W ∣₂
      hit = ProjectedSphere.same simple _ _ (funExt λ z → sym (B.projects (sphere→Join m m z)) ∙ agree (sphere→Join m m z))

      fold : (x : join (S₊ m) (S₊ m)) → fold⋁ (J.J₂.W x) ≡ fst pre x
      fold (inl x) = refl
      fold (inr x) = refl
      fold (push x y i) j = path j i
        where
        path : cong (fold⋁ ∘ J.J₂.W) (push x y) ≡ (σS y ∙ refl) ∙ σS x ∙ refl
        path = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
          ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS x)) ∙ rUnit (σS x))

  abstract
    projection : (z : S₊ (suc k)) → fst W z ≡ fst (fst u z)
    projection z = sym (agree (sphere→Join m m z)) ∙ B.projects (sphere→Join m m z)

  module With (live : isInjective (π'∘∙Hom k W)) where
    private
      module R = ProjectedSphere.At P.project W u live hit
      module Via (b : A.rim (pt (S₊∙ (suc k))) ≡ pt P.F) where
        v : S₊∙ (suc k) →∙ P.F
        v = A.rim , b
        abstract
          projects : ∣ P.project ∘∙ v ∣₂ ≡ ∣ W ∣₂
          projects = ProjectedSphere.same simple _ _ (funExt (fold ∘ sphere→Join m m))

        module Test (size : suc k + 1 ≤ J.t) = R.Via v projects
          (post-surjective k v (isConnectedFun≤ _ _ A.rim size A.connected))

        abstract
          mono : suc k + 1 ≤ J.t → (j : ℕ) → suc j + 2 ≤ J.t →
            isInjective (π'∘∙Hom j u)
          mono size j h = Test.transfer size j
            (post-injective j v (isConnectedFun≤ _ _ A.rim h A.connected))

    abstract
      mono : suc k + 1 ≤ J.t → (j : ℕ) → suc j + 2 ≤ J.t →
        isInjective (π'∘∙Hom j u)
      mono size j h = T.rec (isPropΠ2 λ _ _ → ST.squash₂ _ _)
        (λ q → Via.mono (sym q) size j h) (A.based (A.rim (pt (S₊∙ (suc k)))))

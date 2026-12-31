{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaFibreBoundary where

-- A connecting homomorphism on a Toda value is represented by
-- precomposing the fibre lift of its left nullhomotopy with the
-- last map. Exactness holds for this concrete connecting map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙; cong-∙∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (merid; toSusp; ΩSuspAdjointIso)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import SuspendedClasses using (pointed)
import HigherStems.Toda as Toda
import AdditiveAdjunction

open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Path using (PathP→compPathR)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Algebra.Group.Morphisms using (isInIm)

module Data {X Y : Pointed₀} (i : X →∙ Y) (n : ℕ) where
  module L = π'LES i
  F = L.fib
  H = π'Gr (suc n) Y
  K = π'Gr n F
  enter = L.A→B (suc n)

  proj : F →∙ X
  proj = fst , refl

  module For {A C : Pointed₀} (f : C →∙ X) (g : A →∙ C) (h : S₊∙ (suc n) →∙ A) where
    module U = Toda.Bracket (i ∘∙ f) g h
    Witness : GroupHom H K → fst H → Type₀
    Witness δ x = T.∥ Σ[ v ∈ (A →∙ F) ] (∣ proj ∘∙ v ∣₂ ≡ ∣ f ∘∙ g ∣₂) ×
      (∣ v ∘∙ h ∣₂ ≡ fst δ x) ∥₁

  record Boundary : Type₁ where
    field
      δ : GroupHom H K
      exact : (x : fst H) → isInKer δ x → isInIm enter x
      witness : {A C : Pointed₀} (f : C →∙ X) (g : A →∙ C) (h : S₊∙ (suc n) →∙ A)
        (x : fst H) → For.U.Member f g h x → For.Witness f g h δ x

module Strict (n : ℕ) {X : Pointed₀} {D : Type₀} (b : typ X → D)
    (cn : isConnected 3 D) (cf : isConnectedFun 3 b) where
  Y : Pointed₀
  Y = D , b (pt X)
  i : X →∙ Y
  i = b , refl
  module L = π'LES i
  F = L.fib
  H = π'Gr (suc n) Y
  K = π'Gr n F
  proj = L.fib→A n
  enter = L.A→B (suc n)
  module A = AdditiveAdjunction.On.At Y n
  r : Ω Y →∙ F
  r = (λ p → pt X , sym p) , refl
  δ : GroupHom H K
  δ = compGroupHom (GroupIso→GroupHom A.adj) (π'∘∙Hom n r)

  private
    abstract
      move : (x : typ X) (v : b x ≡ pt Y) (s : x ≡ pt X) →
        Path (typ F) (x , v) (pt X , sym (sym v ∙ cong b s ∙ refl))
      move x v s = J (λ z t → (w : b z ≡ pt Y) →
        Path (typ F) (z , w) (pt X , sym (sym w ∙ cong b (sym t) ∙ refl)))
        (λ w → cong (pt X ,_) (cong sym
          (rUnit (sym w) ∙ cong (sym w ∙_) (rUnit refl)))) (sym s) v

      boundary : (g : S₊∙ (suc (suc n)) →∙ X) → isInKer δ (fst enter ∣ g ∣₂)
      boundary g = pointed (cf (pt Y)) (r ∘∙ A.down (i ∘∙ g)) (const∙ _ _)
        (funExt λ x → cong (λ z → pt X , sym z) (compare x)
          ∙ (λ j → loop x (~ j) , λ k → b (loop x (~ j ∧ ~ k))))
        where
        module B = AdditiveAdjunction.On.At X n
        loop : (x : S₊ (suc n)) → pt X ≡ pt X
        loop = fst (B.down g)
        compare : (x : S₊ (suc n)) → fst (A.down (i ∘∙ g)) x ≡ cong b (loop x)
        compare x = cong (λ z → sym z ∙∙ cong (b ∘ fst g) (toSusp (S₊∙ (suc n)) x) ∙∙ z)
          (sym (rUnit (cong b (snd g))))
          ∙ sym (cong-∙∙ b (sym (snd g)) (cong (fst g) (toSusp (S₊∙ (suc n)) x)) (snd g))

  abstract
    zero : (x : fst (π'Gr (suc n) X)) → isInKer δ (fst enter x)
    zero = ST.elim (λ _ → ST.isSetPathImplicit) boundary

    projects : (x : fst H) → isInKer proj (fst δ x)
    projects = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (constantPointed≡ _ refl)

  private
    cx : isConnected 3 (typ X)
    cx = isConnectedFun→isConnected 3 (isConnectedComp (λ _ → tt) b 3
      (isConnected→isConnectedFun 3 cn) cf)
    module V = AdditiveAdjunction.On.At X n

    module Given (g : S₊∙ (suc (suc n)) →∙ Y)
      (q : r ∘∙ A.down g ≡ const∙ _ _) where
      a : S₊ (suc n) → typ (Ω Y)
      a = fst (A.down g)
      k : S₊ (suc n) → typ (Ω X)
      k x i = fst (fst (q (~ i)) x)

      abstract
        square : (x : S₊ (suc n)) → cong b (k x) ≡ a x
        square x = cong sym (rUnit (sym (cong b (k x))) ∙ cong (sym (cong b (k x)) ∙_) (rUnit refl))
          ∙ cong sym (sym (PathP→compPathR {p = sym (cong b (k x))} {q = refl}
            {r = sym (a x)} {s = refl} (λ j → snd (fst (q j) x))))

        lifts : (k (ptSn (suc n)) ≡ refl) → isInIm enter ∣ g ∣₂
        lifts e = T.∣ ∣ z ∣₂ , isoFunInjective (fst A.adj) _ _
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
             natural x ∙ cong (λ w → cong b (fst w x)) sec ∙ square x))) ∣₁
          where
          z : S₊∙ (suc (suc n)) →∙ X
          z = Iso.fun ΩSuspAdjointIso (k , e)
          sec : V.down z ≡ (k , e)
          sec = Iso.ret ΩSuspAdjointIso (k , e)
          natural : (x : S₊ (suc n)) → fst (A.down (i ∘∙ z)) x ≡ cong b (fst (V.down z) x)
          natural x = cong (λ w → sym w ∙∙ cong (b ∘ fst z) (toSusp (S₊∙ (suc n)) x) ∙∙ w)
            (sym (rUnit (cong b (snd z))))
            ∙ sym (cong-∙∙ b (sym (snd z)) (cong (fst z) (toSusp (S₊∙ (suc n)) x)) (snd z))

        result : isInIm enter ∣ g ∣₂
        result = Tr.rec T.squash₁ lifts
          (fst (isConnectedPath 1 (isConnectedPath 2 cx _ _) (k (ptSn (suc n))) refl))

  abstract
    exact : (x : fst H) → isInKer δ x → isInIm enter x
    exact = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ g p →
      T.rec T.squash₁ (Given.result g) (Iso.fun ST.PathIdTrunc₀Iso p)

  module Terminal {A₀ C : Pointed₀} (f : C →∙ X) (g : A₀ →∙ C) (h : S₊∙ (suc n) →∙ A₀) where
    module U = Toda.Bracket (i ∘∙ f) g h

    Witness = Data.For.Witness i n f g h δ

    private
      module With (p : U.LeftNull) (q : U.RightNull) where
        z : typ A₀ → typ F
        z x = fst f (fst g x) , λ j → fst (p j) x
        m = U.representative p q
        a : S₊ (suc n) → typ (Ω Y)
        a = U.loop p q

        abstract
          square : (x : S₊ (suc n)) → z (fst h x) ≡ fst r (a x)
          square x = move _ (snd (z (fst h x))) (s ∙ snd f)
            ∙ cong (λ w → pt X , sym (sym (snd (z (fst h x))) ∙ w))
              (sym (rUnit _) ∙ cong-∙ b s (snd f) ∙ cong (cong b s ∙_) (rUnit (cong b (snd f))))
            where
            s : fst f (fst g (fst h x)) ≡ fst f (pt C)
            s j = fst f (fst (q j) x)

          normalized : (a (ptSn (suc n)) ≡ refl) → (x : S₊ (suc n)) →
            fst (A.down m) x ≡ a x
          normalized e x = sym (rUnit _)
            ∙ cong-∙ (fst m) (merid x) (sym (merid (ptSn (suc n))))
            ∙ cong (a x ∙_) (cong sym e) ∙ sym (rUnit _)

          build : (e : z (pt A₀) ≡ pt F) → (l : a (ptSn (suc n)) ≡ refl) →
            Witness (U.value (p , q))
          build e l = T.∣ (z , e) ,
            pointed (isConnectedFun→isConnected 3 (isConnectedComp (λ _ → tt) b 3
              (isConnected→isConnectedFun 3 cn) cf)) ((fst , refl) ∘∙ (z , e)) (f ∘∙ g) refl ,
            pointed (cf (pt Y)) ((z , e) ∘∙ h) (r ∘∙ A.down m)
                (funExt λ x → square x ∙ cong (fst r) (sym (normalized l x))) ∣₁

          witness : Witness (U.value (p , q))
          witness = Tr.rec T.squash₁ (λ e → Tr.rec T.squash₁ (build e)
              (fst (isConnectedPath 1 (isConnectedPath 2 cn (pt Y) (pt Y)) (a (ptSn (suc n))) refl)))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (cf (pt Y))) (z (pt A₀)) (pt F)))

    abstract
      lift-value : (x : fst H) → U.Member x → Witness x
      lift-value x = T.rec T.squash₁ λ { ((p , q) , e) → subst Witness e (With.witness p q) }

  theorem : Data.Boundary i n
  theorem = record { δ = δ ; exact = exact ; witness = Terminal.lift-value }

boundary : {X Y : Pointed₀} (i : X →∙ Y) (n : ℕ) → isConnected 3 (typ Y) →
  isConnectedFun 3 (fst i) → Data.Boundary i n
boundary {X} {Y} (b , t) n cy cb =
  J (λ y p → Data.Boundary {X} {typ Y , y} (b , p) n) (Strict.theorem n {X} b cy cb) t

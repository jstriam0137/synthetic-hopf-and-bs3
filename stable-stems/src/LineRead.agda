{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineRead where

-- Read the integral degree of a loop-valued map by adjunction.
-- The loop family and the sphere map need not preserve basepoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Int using (ℤ; pos; _·_; isSetℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; ΩSuspAdjointIso; suspFun∙; toSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr')
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ≅HⁿSⁿ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import CrossPower using (power)
import LineAdjunction as L

norm : (A B : Pointed₀) → (typ A → typ (Ω B)) → A →∙ Ω B
norm A B f = (λ x → f x ∙ sym (f (pt A))) , rCancel _

adj : (A B : Pointed₀) → (typ A → typ (Ω B)) → Susp (typ A) → typ B
adj A B f = fst (Iso.fun (ΩSuspAdjointIso {A = A} {B = B}) (norm A B f))

raw : {X : Type₀} (B : Pointed₀) → (X → typ (Ω B)) → Susp X → typ B
raw B f north = pt B
raw B f south = pt B
raw B f (merid x i) = f x i

abstract
  normalized : (A B : Pointed₀) (f : A →∙ Ω B) → norm A B (fst f) ≡ f
  normalized A B f = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
    cong (λ z → fst f x ∙ sym z) (snd f) ∙ sym (rUnit _))

  raw-adj : (A B : Pointed₀) (f : A →∙ Ω B) → raw B (fst f) ≡ adj A B (fst f)
  raw-adj A B f = funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
    ∙ cong (fst ∘ Iso.fun (ΩSuspAdjointIso {A = A} {B = B})) (sym (normalized A B f))

degree-coord : (n : ℕ) → GroupEquiv (π'Gr n (S₊∙ (suc n))) ℤGroup
degree-coord n = compGroupEquiv (πₙSⁿ≅HⁿSⁿ n) (GroupIso→GroupEquiv (Hⁿ-Sⁿ≅ℤ n))

module Read (m : ℕ) where
  S = S₊∙ (suc m)
  B = S₊∙ (suc (suc m))
  module A = L.On B m
  c = compGroupEquiv (invGroupEquiv A.down) (degree-coord (suc m))
  val : (S →∙ Ω B) → ℤ
  val f = fst (fst c) ST.∣ f ∣₂

  mul : ℕ → (S →∙ Ω B) → S →∙ Ω B
  mul zero f = const∙ _ _
  mul (suc n) f = A.join f (mul n f)

  abstract
    unroll : (f : S →∙ Ω B) → val f ≡ degree (suc (suc m)) (fst (Iso.fun A.adj f))
    unroll f = refl

    computed : (n : ℕ) (f : S →∙ Ω B) (x : typ S) → fst (mul n f) x ≡ power n (fst f x)
    computed zero f x = refl
    computed (suc n) f x = cong (fst f x ∙_) (computed n f x)

    multiple : (n : ℕ) (f : S →∙ Ω B) →
      ST.∣ mul n f ∣₂ ≡ pos n ℤ[ π'Gr m (Ω B) ]· ST.∣ f ∣₂
    multiple zero f = refl
    multiple (suc n) f = cong ST.∣_∣₂ (A.combine f (mul n f))
      ∙ cong (·π' m ST.∣ f ∣₂) (multiple n f)

    read-unit : (g : typ S → typ S) → g (pt S) ≡ pt S → (x : typ S) →
      fst (A.lower (suspFun∙ g)) x ≡ toSusp S (g x)
    read-unit g p x =
      sym (doubleCompPath-filler refl (cong (fst (suspFun∙ g)) (toSusp S x)) refl)
      ∙ cong-∙ (fst (suspFun∙ g)) (merid x) (sym (merid (pt S)))
      ∙ cong (λ y → merid (g x) ∙ sym (merid y)) p

    read : (n : ℕ) (g : typ S → typ S) →
      val (norm S B (power n ∘ toSusp S ∘ g)) ≡ pos n · degree (suc m) g
    read n g = Tr.rec (isSetℤ _ _) (λ p →
      cong val (cong (norm S B) (funExt (λ x → sym (computed n f x
        ∙ cong (power n) (read-unit g p x)))) ∙ normalized S B (mul n f))
      ∙ cong (fst (fst c)) (multiple n f) ∙ homPresℤ· (GroupEquiv→GroupHom c) ST.∣ f ∣₂ (pos n)
      ∙ sym (ℤ·≡· (pos n) (val f)) ∙ cong (pos n ·_) (unroll f
        ∙ cong (λ h → degree (suc (suc m)) (fst h)) (Iso.sec A.adj (suspFun∙ g))
        ∙ sym (degreeSusp (suc m) g)))
      (fst (isConnectedPath 1 (isConnectedSubtr' m 2 (sphereConnected (suc m))) (g (pt S)) (pt S)))
      where
      f : S →∙ Ω B
      f = A.lower (suspFun∙ g)

abstract
  unit-degree : (m n : ℕ) (g : S₊ (suc m) → S₊ (suc m)) →
    degree (suc (suc m)) (adj (S₊∙ (suc m)) (S₊∙ (suc (suc m)))
      (power n ∘ toSusp (S₊∙ (suc m)) ∘ g)) ≡ pos n · degree (suc m) g
  unit-degree m n g = sym (Read.unroll m (norm (Read.S m) (Read.B m) (power n ∘ toSusp (Read.S m) ∘ g)))
    ∙ Read.read m n g

  raw-degree : (m n : ℕ) (g : S₊ (suc m) → S₊ (suc m)) →
    degree (suc (suc m)) (raw (S₊∙ (suc (suc m)))
      (power n ∘ toSusp (S₊∙ (suc m)) ∘ g)) ≡ pos n · degree (suc m) g
  raw-degree m n g = Tr.rec (isSetℤ _ _)
    (λ p → cong (degree (suc (suc m))) (raw-adj S B (f , p)) ∙ unit-degree m n g)
    (fst (isConnectedPath 1 (isConnectedSubtr' m 2
      (isConnectedPath (suc (suc m)) (sphereConnected (suc (suc m))) (pt B) (pt B))) (f (pt S)) refl))
    where
    S : Pointed₀
    S = S₊∙ (suc m)
    B : Pointed₀
    B = S₊∙ (suc (suc m))
    f : typ S → typ (Ω B)
    f = power n ∘ toSusp S ∘ g

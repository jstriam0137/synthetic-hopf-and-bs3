{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphericalJamesCup where

-- The suspension recursion for the integral cup already takes values
-- in the sphere on spherical arguments. Writing the target index in
-- the library cup convention avoids transports and arbitrary choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; σSn; sphereConnected)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid; toSusp; toSuspPointed)
import Cubical.HITs.Truncation as T
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.Foundations.Equiv using (_≃_; equivToIso; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK)
import Cubical.HITs.James.Base as J
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as P
import JamesWordClasses
import JamesWordDetection
import SelectedJamesPairs

cup : (i j : ℕ) → S₊ (suc i) → S₊ (suc j) → S₊ (2 + (i + j))
cup zero j base y = north
cup zero j (loop r) y = σSn (suc j) y r
cup (suc i) j north y = north
cup (suc i) j south y = north
cup (suc i) j (merid x r) y = σSn (2 + (i + j)) (cup i j x y) r

abstract
  realizes : (i j : ℕ) (x : S₊ (suc i)) (y : S₊ (suc j)) →
    T.∣ cup i j x y ∣ₕ ≡ _⌣ₖ_ {n = suc i} {m = suc j} T.∣ x ∣ₕ T.∣ y ∣ₕ
  realizes zero j base y = refl
  realizes zero j (loop r) y = refl
  realizes (suc i) j north y = refl
  realizes (suc i) j south y = refl
  realizes (suc i) j (merid x r) y s =
    Kn→ΩKn+1 (2 + (i + j)) (realizes i j x y s) r

  left : (i j : ℕ) (x : S₊ (suc i)) → cup i j x (ptSn (suc j)) ≡ north
  left zero j base = refl
  left zero j (loop r) s = snd (toSuspPointed (S₊∙ (suc j))) s r
  left (suc i) j north = refl
  left (suc i) j south = refl
  left (suc i) j (merid x r) s = (cong (σSn (2 + (i + j))) (left i j x)
    ∙ snd (toSuspPointed (S₊∙ (2 + (i + j))))) s r

choice : (d : ℕ) → SelectedJamesPairs.At.Choice d
choice d = (λ { (x , y) → cup a a x y , realizes a a x y }) ,
  (λ x → cong (toSusp Y) (left a a x) ∙ snd (toSuspPointed Y)) ,
  (λ _ → snd (toSuspPointed Y))
  where
  a = suc d
  Y = S₊∙ (2 + (a + a))

module _ (d : ℕ) where
  private
    n = 2 + d
    m = 2 + (suc d + suc d)
    X = S₊∙ n
    Y = S₊∙ (suc m)
    V = typ (Ω Y)
    σ = toSuspPointed X
    module W = JamesWordClasses.At d
    module Cup = SelectedJamesPairs.At.Cup d

  module At (e : typ (Ω (S₊∙ (suc n))) ≃ J.James X)
      (unit : (x : typ X) → fst e (fst σ x) ≡ x J.∷ J.[])
      (v : V → coHomK m)
      (rule : (x : S₊ m) → v (toSusp (S₊∙ m) x) ≡ T.∣ x ∣ₕ) where
    open Cup public using (James)
    private module Pick = SelectedJamesPairs.At.With d e unit v rule

    abstract
      chosen : Σ[ f ∈ James ] Cup.Agreement e v f
      chosen = Pick.On.h (choice d) , Pick.On.agree (choice d)

    h = fst chosen
    agree = snd chosen

    -- The explicit representative computes the previous descended
    -- invariant. The equality holds for all set-valued invariants.
    abstract
      previous : {Z : Type₀} (z : isSet Z) (F : (f : James) → Cup.Agreement e v f → Z) →
        Pick.Value.value z F ≡ F h agree
      previous z F = Pick.Value.computes z F (choice d)

    Agreement : James → Type₀
    Agreement f = (f ∘∙ σ ≡ const∙ X (Ω Y)) ×
      (S.∣ v ∘ fst f ∣₂ ≡ S.∣ W.quadratic ∘ fst e ∣₂)

    private
      connected : isConnected 2 W.Words
      connected = subst (isConnected 2) (isoToPath (equivToIso e))
        (isConnectedSubtr' (suc d) 2 (isConnectedPath (suc n) (sphereConnected (suc n)) _ _))
      module Test = JamesWordDetection.At.Connected d connected

    abstract
      compare : (f : James) → Cup.Agreement e v f → Agreement f
      compare f p = fst p , cong S.∣_∣₂ (funExt λ x → cong (v ∘ fst f) (sym (retEq e x)))
        ∙ cong (S.map (_∘ fst e)) (Test.two (v ∘ fst f ∘ invEq e) W.quadratic
          (λ x y → snd p x y ∙ sym (W.two x y)))

    selected : Σ[ f ∈ James ] Agreement f
    selected = h , compare h agree

    extension : P.∥ Σ[ f ∈ James ] Agreement f ∥₁
    extension = P.∣ selected ∣₁

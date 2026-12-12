{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.SphereSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; sucℤ)
open import Cubical.HITs.Sn using (S₊∙; S₊; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedFunSubtr; connectedTruncEquiv)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)

-- A small presentation using just the modules in the generator archive.
-- With the full Cubical library, the two fields are inputs to mkSpectrum.
record OmegaSpectrum : Type₁ where
  field
    level : ℤ → Pointed₀
    deloop : (i : ℤ) → level i ≃∙ Ω (level (sucℤ i))
open OmegaSpectrum public

-- Compute π₇ at the eighth space, so that a representative is a map S¹⁵ → E₈.
seventh : OmegaSpectrum → Group₀
seventh E = π'Gr 14 (level E (pos 8))

-- At spectrum index d = 9 + k take the (d + 7)-type truncation of Sᵈ.
-- Cubical's hLevel index is two higher than the homotopy truncation index.
high : ℕ → Pointed₀
high k = T.hLevelTrunc∙ (18 + k) (S₊∙ (9 + k))

private
  range : (k : ℕ) → k + (18 + k) ≡ (9 + k) + (9 + k)
  range k = +-assoc k 9 (9 + k) ∙ cong (_+ (9 + k)) (+-comm k 9)

  stable : (k : ℕ) → isConnectedFun (18 + k) (fst (toSuspPointed (S₊∙ (9 + k))))
  stable k = isConnectedFunSubtr (18 + k) k _
    (subst (λ n → isConnectedFun n (fst (toSuspPointed (S₊∙ (9 + k))))) (sym (range k))
      (isConnectedσ (8 + k) {A = S₊∙ (9 + k)} (sphereConnected (9 + k))))

  high-step : (k : ℕ) → high k ≃∙ Ω (high (suc k))
  high-step k = compEquiv∙ first (invEquiv∙ second)
    where
    middle = T.hLevelTrunc∙ (18 + k) (Ω (S₊∙ (10 + k)))
    first : high k ≃∙ middle
    first = connectedTruncEquiv (18 + k) (fst (toSuspPointed (S₊∙ (9 + k)))) (stable k) ,
      cong T.∣_∣ₕ (snd (toSuspPointed (S₊∙ (9 + k))))
    second : Ω (high (suc k)) ≃∙ middle
    second = isoToEquiv (T.PathIdTruncIso (18 + k)) , transportRefl T.∣ refl ∣ₕ

  down : ℕ → Pointed₀
  down zero = high 0
  down (suc n) = Ω (down n)

-- All integer levels, including the negative ones. Below degree nine
-- the structure equivalences are identities by construction.
sphere≤7 : OmegaSpectrum
level sphere≤7 (pos 0) = down 9
level sphere≤7 (pos 1) = down 8
level sphere≤7 (pos 2) = down 7
level sphere≤7 (pos 3) = down 6
level sphere≤7 (pos 4) = down 5
level sphere≤7 (pos 5) = down 4
level sphere≤7 (pos 6) = down 3
level sphere≤7 (pos 7) = down 2
level sphere≤7 (pos 8) = down 1
level sphere≤7 (pos (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))) = high k
level sphere≤7 (negsuc k) = down (10 + k)
deloop sphere≤7 (pos 0) = idEquiv _ , refl
deloop sphere≤7 (pos 1) = idEquiv _ , refl
deloop sphere≤7 (pos 2) = idEquiv _ , refl
deloop sphere≤7 (pos 3) = idEquiv _ , refl
deloop sphere≤7 (pos 4) = idEquiv _ , refl
deloop sphere≤7 (pos 5) = idEquiv _ , refl
deloop sphere≤7 (pos 6) = idEquiv _ , refl
deloop sphere≤7 (pos 7) = idEquiv _ , refl
deloop sphere≤7 (pos 8) = idEquiv _ , refl
deloop sphere≤7 (pos (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))) = high-step k
deloop sphere≤7 (negsuc zero) = idEquiv _ , refl
deloop sphere≤7 (negsuc (suc k)) = idEquiv _ , refl

open import Cubical.Homotopy.Group.Base using (πGr; πIso; GrIso-πΩ-π; π'Gr≅πGr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupIso→GroupEquiv; compGroupEquiv; invGroupEquiv; idGroupEquiv)

-- The intrinsic definition uses the zeroth space of the spectrum.
π₇ˢ : OmegaSpectrum → Group₀
π₇ˢ E = πGr 6 (level E (pos 0))

-- Read it at any nonnegative level. This works for every Ω-spectrum.
private
  next : (E : OmegaSpectrum) (k : ℕ) →
    GroupEquiv (πGr (6 + k) (level E (pos k))) (πGr (7 + k) (level E (pos (suc k))))
  next E k = compGroupEquiv (πIso (deloop E (pos k)) (6 + k))
    (GroupIso→GroupEquiv (GrIso-πΩ-π {A = level E (pos (suc k))} (6 + k)))

at-level : (E : OmegaSpectrum) (k : ℕ) → GroupEquiv (π₇ˢ E) (πGr (6 + k) (level E (pos k)))
at-level E zero = idGroupEquiv
at-level E (suc k) = compGroupEquiv (at-level E k) (next E k)

read₈ : (E : OmegaSpectrum) → GroupEquiv (π₇ˢ E) (seventh E)
read₈ E = compGroupEquiv (at-level E 8)
  (invGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr 14 (level E (pos 8)))))

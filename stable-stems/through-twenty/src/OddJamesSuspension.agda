{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddJamesSuspension where

-- The first axis of the commutator splitting is the suspension
-- homomorphism. If the second axis has no p-torsion, the splitting
-- transfers the p-lifting square directly to suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import CyclicStabilization using (combine)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (Inverse)
open import MultipleLift using (Divides; module By)
open import PrimaryVanishing using (Free)
open import SevenFibreHopf using (module Adj)
import PrimaryVanishing
import ProductInclusion
import JamesCommutator
import OddJamesTransfer

module At (r p : ℕ) (u : Inverse p 2) (t : ℕ) where
  private
    l = r · 2
    open JamesCommutator.On l
    module J₀ = OddJamesTransfer.On r p u
    n = d + t
    U = J.James∙ B
    module P = ProductInclusion.At X U n

    second : GroupEquiv (π'Gr n U) (π'Gr (suc n) (S₊∙ (suc (d + d))))
    second = compGroupEquiv
      (π'Iso n (JL.J≃∙ΩΣ B (isConnectedSubtr' (2 + (l + d)) 2 (sphereConnected (d + d)))))
      (GroupIso→GroupEquiv (Adj.adj B n))

    first : GroupEquiv (π'Gr n (J.James∙ X)) (π'Gr (suc n) (S₊∙ (suc d)))
    first = compGroupEquiv (π'Iso n (JL.J≃∙ΩΣ X c)) (GroupIso→GroupEquiv (Adj.adj X n))

    f = π'∘∙Hom n J₀.f
    end = GroupEquiv→GroupHom first
    all = compGroupHom (compGroupHom P.inclusion f) end

  E = suspMapπ'Hom {A = X} n
  High = π'Gr (suc n) (S₊∙ (suc (d + d)))

  abstract
    commute : (x : fst (π'Gr n X)) → fst all x ≡ fst E x
    commute = S.elim (λ _ → S.isSetPathImplicit) λ h →
      cong (fst (Adj.up X n)) (cong S.∣_∣₂
        (→∙Homogeneous≡ {g∙ = toSuspPointed X ∘∙ h} (isHomogeneousPath _ _) (funExt λ y →
          cong (invEq e) (sym (letter (fst h y))) ∙ retEq e (σ (fst h y)))))
      ∙ cong S.∣_∣₂ (sym (bot□ n h))

    divide : Free p High → Divides p E
    divide h = By.identify p all E commute (By.compose p (compGroupHom P.inclusion f) end
      (By.compose p P.inclusion f
        (P.divide p (PrimaryVanishing.At.via p (invGroupEquiv second) h))
        (J₀.divide t)) (By.equivalence p first))

  -- Keep both axes whenever the complementary group has p-torsion.
  Low = π'Gr n X
  Target = π'Gr (suc n) (S₊∙ (suc d))
  low-comm = π'-comm (2 + (l + t)) {A = X}
  high-comm = π'-comm n {A = S₊∙ (suc (d + d))}
  comm = π'-comm n {A = S₊∙ (suc d)}

  private
    module L₀ = GroupStr (snd Low)
    module H₀ = GroupStr (snd High)
    module T₀ = GroupStr (snd Target)
    coordinates = compGroupEquiv (GroupEquivDirProd (idGroupEquiv {G = Low}) (invGroupEquiv second))
      P.pairing
    pre = GroupEquiv→GroupHom coordinates
    post = compGroupHom f end
    total = compGroupHom pre post
    include : GroupHom High (DirProd Low High)
    include = (λ y → L₀.1g , y) , makeIsGroupHom (λ x y → ≡-× (sym (L₀.·IdR _)) refl)

  axis : GroupHom High Target
  axis = compGroupHom include total
  pair = combine comm E axis

  private
    open IsGroupHom
    abstract
      left : (x : fst Low) → fst total (x , H₀.1g) ≡ fst E x
      left x = cong (fst post) (cong (λ y → fst (fst P.pairing) (x , y))
        (pres1 (snd (invGroupEquiv second))) ∙ P.first x) ∙ commute x

      together : (z : fst (DirProd Low High)) → fst total z ≡ fst pair z
      together (x , y) = cong (fst total) (≡-× (sym (L₀.·IdR x)) (sym (H₀.·IdL y)))
        ∙ pres· (snd total) (x , H₀.1g) (L₀.1g , y)
        ∙ cong (T₀._· fst axis y) (left x)

      total-square : Divides p total
      total-square = By.compose p pre post (By.equivalence p coordinates)
        (By.compose p f end (J₀.divide t) (By.equivalence p first))

      right-square : Free p Low → Divides p include
      right-square free x y e = T.∣ snd y ,
        (sym (homPresℤ· q y (pos p)) ∙ cong snd e) ,
        ≡-× (sym (free (fst y) (sym (homPresℤ· a y (pos p)) ∙ cong fst e))) refl ∣₁
        where
        a : GroupHom (DirProd Low High) Low
        a = fst , makeIsGroupHom λ _ _ → refl
        q : GroupHom (DirProd Low High) High
        q = snd , makeIsGroupHom λ _ _ → refl

  abstract
    square : Divides p pair
    square = By.identify p total pair together total-square

    divide-axis : Free p Low → Divides p axis
    divide-axis h = By.compose p include total (right-square h) total-square

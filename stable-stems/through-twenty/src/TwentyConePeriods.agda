{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyConePeriods where

-- Project the extended class to ΩS⁴⁷. The coefficient of the
-- third cell lies in the seventeenth stem, hence has exponent two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.SuspensionMap using (bot□; botᵣIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)

private module StableMappingPowers where
  -- Transport power estimates on maps into ΩΣX back to stable classes.
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  module Op (G : Group₀) where
    open GroupStr (snd G) public
  open import DyadicPowers using (dyadic; natural)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv)
  import DyadicPowers
  import Puppe
  open ST using (∣_∣₂)
  open IsGroupHom

  module At (S : Pointed₀) (m : ℕ) (stable : isEquiv (fst (suspMapπ'Hom {A = S} m))) where
    module A = Puppe.Spheres S
    module L = Puppe.Loops A.Y using (H; pull)
    X = π'Gr m S
    H = L.H (S₊∙ (suc m))
    σ = toSuspPointed S
    module Unit where
      private up = suspMapπ'Hom {A = S} m
      e : GroupEquiv X H
      e = compGroupEquiv {F = X} {G = π'Gr (suc m) A.Y} {H = H} ((fst up , stable) , snd up) (A.sphere m)
      E = GroupEquiv→GroupHom e

      abstract
        formula : (f : S₊∙ (suc m) →∙ S) → fst E ∣ f ∣₂ ≡ ∣ σ ∘∙ f ∣₂
        formula f = cong (fst (fst (A.sphere m))) (cong ∣_∣₂ (bot□ {A = S} m f))
          ∙ cong ∣_∣₂ (Iso.ret (botᵣIso {A = S} (suc m)) (σ ∘∙ f))

        reflect : (x : fst X) → fst E x ≡ Op.1g H → x ≡ Op.1g X
        reflect x p = sym (retEq (fst e) x) ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd e)))
          ∙ retEq (fst e) _

    open Unit

    abstract
      send : (n : ℕ) → ((x : fst X) → dyadic X n x ≡ Op.1g X) →
        (x : fst H) → dyadic H n x ≡ Op.1g H
      send n t x = cong (dyadic H n) (sym (secEq (fst e) x))
        ∙ sym (natural E n y) ∙ cong (fst E) (t y) ∙ pres1 (snd E)
        where
        y : fst X
        y = invEq (fst e) x

      transfer : {D : Pointed₀} (b : D →∙ S) (v : S₊∙ (suc m) →∙ D) (n : ℕ) →
        dyadic (L.H D) n ∣ σ ∘∙ b ∣₂ ≡ Op.1g (L.H D) → dyadic X n ∣ b ∘∙ v ∣₂ ≡ Op.1g X
      transfer {D} b v n z = reflect (dyadic X n ∣ b ∘∙ v ∣₂) (natural E n ∣ b ∘∙ v ∣₂ ∙ cong (dyadic H n)
        (formula (b ∘∙ v) ∙ cong ∣_∣₂ (sym (∘∙-assoc σ b v)))
        ∙ sym (natural p n ∣ σ ∘∙ b ∣₂) ∙ cong (fst p) z ∙ pres1 (snd p))
        where
        p : GroupHom (L.H D) H
        p = L.pull v

    module Compare (comm : (x y : fst X) → Op._·_ X x y ≡ Op._·_ X y x)
      {D : Pointed₀} {Z : Group₀} (p : GroupHom (L.H D) Z)
      (n : ℕ) (kernel : (x : fst (L.H D)) → isInKer p x → dyadic (L.H D) n x ≡ Op.1g (L.H D)) where
      module V = DyadicPowers.At (Group→AbGroup X comm) using (mul)
      module B = Op (L.H D)
      module C = Op Z
      module U = Op X
      module Along (v : S₊∙ (suc m) →∙ D) where
        private
          f : GroupHom (L.H D) X
          f = compGroupHom (L.pull v) (GroupEquiv→GroupHom (invGroupEquiv e))
          g = compGroupHom f (V.mul n)

          abstract
            read : (b : D →∙ S) → fst g ∣ σ ∘∙ b ∣₂ ≡ dyadic X n ∣ b ∘∙ v ∣₂
            read b = cong (dyadic X n) (cong (invEq (fst e))
              (cong ∣_∣₂ (∘∙-assoc σ b v) ∙ sym (formula (b ∘∙ v))) ∙ retEq (fst e) ∣ b ∘∙ v ∣₂)

            compare : (x y : fst (L.H D)) → fst p x ≡ fst p y → fst g x ≡ fst g y
            compare x y h = GroupTheory.·CancelR X (U.inv (fst g y))
              (sym (cong (fst g x U.·_) (presinv (snd g) y)) ∙ sym (pres· (snd g) x (B.inv y))
                ∙ sym (natural f n d) ∙ cong (fst f) (kernel d k)
                ∙ pres1 (snd f) ∙ sym (U.·InvR _))
              where
              d : fst (L.H D)
              d = x B.· B.inv y
              k : isInKer p d
              k = pres· (snd p) x (B.inv y) ∙ cong₂ C._·_ h (presinv (snd p) y) ∙ C.·InvR _

        abstract
          same : (b b′ : D →∙ S) → fst p ∣ σ ∘∙ b ∣₂ ≡ fst p ∣ σ ∘∙ b′ ∣₂ →
            dyadic X n ∣ b ∘∙ v ∣₂ ≡ dyadic X n ∣ b′ ∘∙ v ∣₂
          same b b′ h = sym (read b) ∙ compare ∣ σ ∘∙ b ∣₂ ∣ σ ∘∙ b′ ∣₂ h ∙ read b′

open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import DyadicPowers using (module Op; dyadic; natural)
open import StableStems.Range using (module Stem)
open import TwentyConeRepresentative using (module At; Track; S; Member)

import SeventeenExponent
import DyadicThreeCell
open ST using (∣_∣₂)
open IsGroupHom

X = π'Gr 65 S
private
  module A = StableMappingPowers.At S 62 (snd (fst (Stem.step 17 27)))
  module E = StableMappingPowers.At S 65 (snd (fst (Stem.step 20 24))) using (module Compare; transfer)
  σ = toSuspPointed S

module On (r : Track) (b : At.D r →∙ S) where
  module R = At r using (module Along; module M; D)
  module B = R.Along b using (module Post; bottom; value)
  module C = DyadicThreeCell.At 58 61 R.M.U.c (S₊∙ 47) using (module Given; X; bottom)
  module D = C.Given (A.send 1 SeventeenExponent.twice)
  module Compare = E.Compare (π'-comm 64 {A = S}) C.bottom 2 D.four using (module Along)
  B′ : fst C.X
  B′ = ∣ σ ∘∙ b ∣₂

  abstract
    four : (q : R.M.Right) → ∣ B.bottom ∣₂ ≡ 1π' 60 → dyadic X 2 ∣ B.value q ∣₂ ≡ Op.1g X
    four q z = E.transfer b (R.M.coextension q) 2 (D.four B′ (cong ∣_∣₂ (B.Post.restrict σ)
      ∙ cong (ST.map (σ ∘∙_)) z ∙ cong ∣_∣₂ (constantPointed≡ (σ ∘∙ const∙ _ _) (funExt λ _ → snd σ))))

    eight : (q : R.M.Right) → dyadic X 3 ∣ B.value q ∣₂ ≡ Op.1g X
    eight q = E.transfer b (R.M.coextension q) 3 (D.eight B′)

    agree : (q : R.M.Right) (b′ : R.D →∙ S) → ∣ B.bottom ∣₂ ≡ ∣ R.Along.bottom b′ ∣₂ →
      dyadic X 2 ∣ B.value q ∣₂ ≡ dyadic X 2 ∣ R.Along.value b′ q ∣₂
    agree q b′ p = Compare.Along.same (R.M.coextension q) b b′ (cong ∣_∣₂ (B.Post.restrict σ)
      ∙ cong (ST.map (σ ∘∙_)) p ∙ cong ∣_∣₂ (sym (R.Along.Post.restrict b′ σ)))

abstract
  four : (x : fst X) → Member (1π' 60) x → dyadic X 2 x ≡ Op.1g X
  four x = T.rec (ST.squash₂ _ _) λ { (r , m) → T.rec (ST.squash₂ _ _)
    (λ { (b , q , z , p) → cong (dyadic X 2) (sym p) ∙ On.four r b q z }) m }

  eight : (y : π' 60 S) (x : fst X) → Member y x → dyadic X 3 x ≡ Op.1g X
  eight y x = T.rec (ST.squash₂ _ _) λ { (r , m) → T.rec (ST.squash₂ _ _)
    (λ { (b , q , _ , p) → cong (dyadic X 3) (sym p) ∙ On.eight r b q }) m }

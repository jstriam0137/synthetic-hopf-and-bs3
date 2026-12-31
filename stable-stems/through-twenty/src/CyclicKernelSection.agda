{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicKernelSection where

-- Lifting doubles inside ker g lets us normalize any primitive
-- binary value to a specified generator without changing its g-image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open IsGroupHom

-- A prescribed lift of the generator determines a section as soon as
-- it satisfies the defining relation for the cyclic source.
module Section {G Y : Group₀} (k : ℕ) (e : GroupEquiv (ℤGroup/ suc (suc k)) Y)
    (f : GroupHom G Y) (z : fst G) (q : fst f z ≡ Chart.generator (suc k) Y e)
    (t : Period (suc (suc k)) G z) where
  private
    module K = Chart (suc k) Y e
    module P = Generated G z (suc k) t
  section : GroupHom Y G
  section = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) P.hom

  abstract
    lifts : (v : fst Y) → fst f (fst section v) ≡ v
    lifts v = homPresℤ· f z (pos (fst (invEq (fst e) v)))
      ∙ cong (pos (fst (invEq (fst e) v)) ℤ[ Y ]·_) q ∙ K.generates v

    chosen : fst section K.generator ≡ z
    chosen = cong (fst P.hom) (retEq (fst e) (1 , tt)) ∙ GroupStr.·IdR (snd G) z

    annihilated : {D : Group₀} (g : GroupHom G D) → isInKer g z →
      (v : fst Y) → isInKer g (fst section v)
    annihilated {D} g p v = homPresℤ· g z (pos (fst (invEq (fst e) v)))
      ∙ cong (pos (fst (invEq (fst e) v)) ℤ[ D ]·_) p
      ∙ rUnitℤ· D (pos (fst (invEq (fst e) v)))

module At {G Y D : Group₀} (c : Comm Y) (k : ℕ)
  (e : GroupEquiv (ℤGroup/ (suc k · 2)) Y) (f : GroupHom G Y) (g : GroupHom G D)
  (s : GroupHom Y G) (read : (y : fst Y) → fst f (fst s y) ≡ pos 2 ℤ[ Y ]· y)
  (kill : (y : fst Y) → isInKer g (fst s y)) where

  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd Y)
    module C = GroupStr (snd D)
    module K = Chart (suc (k · 2)) Y e
    u = K.generator
    y = fst s u
    double = u B.· u

    abstract
      twice : double ≡ fst f y
      twice = cong (u B.·_) (sym (B.·IdR u)) ∙ sym (read u)

      half : Period (suc k) Y double
      half = cong (pos (suc k) ℤ[ Y ]·_) (twice ∙ read u) ∙ sym (multiply Y u (suc k) 2)
        ∙ K.period u

      step : {a : fst D} (n : ℕ) (x : fst G) → fst f x ≡ pos n ℤ[ Y ]· u → fst g x ≡ a →
        ¬ Period (suc k) Y (pos n ℤ[ Y ]· u) →
        Σ[ z ∈ fst G ] (fst f z ≡ u) × (fst g z ≡ a)
      step zero x q p nz = Empty.rec (nz (rUnitℤ· Y (pos (suc k))))
      step (suc zero) x q p nz = x , q ∙ B.·IdR u , p
      step {a} (suc (suc n)) x q p nz = step n (A.inv y A.· x)
        (pres· (snd f) (A.inv y) x ∙ cong₂ B._·_ (presinv (snd f) y ∙ cong B.inv (sym twice))
          (q ∙ B.·Assoc u u v)
          ∙ B.·Assoc (B.inv double) double v ∙ cong (B._· v) (B.·InvL double) ∙ B.·IdL v)
        (pres· (snd g) (A.inv y) x ∙ cong₂ C._·_ (presinv (snd g) y ∙ cong C.inv (kill u)) p
          ∙ cong (C._· a) (sym (C.·IdR _) ∙ C.·InvL C.1g) ∙ C.·IdL a)
        (λ t → nz (cong (pos (suc k) ℤ[ Y ]·_) (B.·Assoc u u v)
          ∙ pres· (snd (Torsion.scale Y c (suc k))) double v
          ∙ cong₂ B._·_ half t ∙ B.·IdL _))
        where
        v : fst Y
        v = pos n ℤ[ Y ]· u

  abstract
    normalize : (x : fst G) {a : fst D} → fst g x ≡ a → ¬ Period (suc k) Y (fst f x) →
      Σ[ z ∈ fst G ] (fst f z ≡ u) × (fst g z ≡ a)
    normalize x p q = step (fst (invEq (fst e) (fst f x))) x (sym (K.generates (fst f x))) p
      (λ t → q (subst (Period (suc k) Y) (K.generates (fst f x)) t))

  module With (x : fst G) (p : isInKer g x) (q : ¬ Period (suc k) Y (fst f x))
    (exp : (z : fst G) → Period (suc k · 2) G z) where
    private
      witness = normalize x p q
      z = fst witness
      module S = Section (k · 2) e f z (fst (snd witness)) (exp z)
    open S public using (section; lifts)
    dies : (v : fst Y) → isInKer g (fst section v)
    dies = S.annihilated g (snd (snd witness))

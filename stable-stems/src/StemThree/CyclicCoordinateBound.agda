{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.CyclicCoordinateBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Nat as N
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _·_; _+_; -_; pos·pos; -DistL·; -Cancel)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; Ker; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin; ℤ→Fin-presinv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read; extension)

modulo : (n : ℕ) → GroupHom ℤGroup (ℤGroup/ (suc n))
modulo n = ℤ→Fin n , isHomℤ→Fin n

private
  positive-multiple : (n x : ℕ) → ℤ→Fin n (pos x) ≡ GroupStr.1g (snd (ℤGroup/ (suc n))) →
    Σ[ t ∈ ℤ ] t · pos (suc n) ≡ pos x
  positive-multiple n x p = pos quotient , sym (pos·pos quotient (suc n))
    ∙ cong pos (N.·-comm quotient (suc n)
      ∙ sym (cong (N._+ (suc n N.· quotient)) (cong fst p))
      ∙ ≡remainder+quotient (suc n) x)
    where
    quotient = quotient x / suc n

-- A zero finite residue supplies an actual integral multiple, including
-- for negative input coordinates.
modulo-zero-multiple : (n : ℕ) (z : ℤ) →
  fst (modulo n) z ≡ GroupStr.1g (snd (ℤGroup/ (suc n))) →
  Σ[ t ∈ ℤ ] t · pos (suc n) ≡ z
modulo-zero-multiple n (pos x) p = positive-multiple n x p
modulo-zero-multiple n (negsuc x) p = (- fst positive) ,
  sym (-DistL· (fst positive) (pos (suc n))) ∙ cong -_ (snd positive)
  where
  M = ℤGroup/ (suc n)
  positive = positive-multiple n (suc x)
    (ℤ→Fin-presinv n (negsuc x) ∙ cong (GroupStr.inv (snd M)) p ∙ GroupTheory.inv1g M)

module _ {G H : Group₀} (h : GroupHom G H) (c : GroupHom G ℤGroup)
  (n : ℕ) (k₀ : fst G) (coordinate : fst c k₀ ≡ pos (suc n))
  (null : fst h k₀ ≡ GroupStr.1g (snd H)) where
  private
    module GG = GroupStr (snd G)
    module HH = GroupStr (snd H)
    q : GroupHom G (ℤGroup/ (suc n))
    q = compGroupHom c (modulo n)

    weight : Ker q → ℤ
    weight (g , p) = fst (modulo-zero-multiple n (fst c g) p)

    correction : Ker q → fst G
    correction z = weight z ℤ[ G ]· k₀

    correction-coordinate : (z : Ker q) → fst c (correction z) ≡ fst c (fst z)
    correction-coordinate (g , p) = homPresℤ· c k₀ (weight (g , p))
      ∙ cong (weight (g , p) ℤ[ ℤGroup ]·_) coordinate
      ∙ sym (ℤ·≡· (weight (g , p)) (pos (suc n)))
      ∙ snd (modulo-zero-multiple n (fst c g) p)

    correction-null : (z : Ker q) → fst h (correction z) ≡ HH.1g
    correction-null z = homPresℤ· h k₀ (weight z)
      ∙ cong (weight z ℤ[ H ]·_) null ∙ rUnitℤ· H (weight z)

    normalized : Ker q → Ker c
    normalized z = (fst z GG.· GG.inv (correction z)) ,
      (IsGroupHom.pres· (snd c) (fst z) _
      ∙ cong (fst c (fst z) +_) (IsGroupHom.presinv (snd c) (correction z))
      ∙ cong (λ a → fst c (fst z) + (- a)) (correction-coordinate z)
      ∙ -Cancel (fst c (fst z)))

    normalized-read : (z : Ker q) → kernel-read h c (normalized z) ≡ kernel-read h q z
    normalized-read z = IsGroupHom.pres· (snd h) (fst z) _
      ∙ cong (fst h (fst z) HH.·_) (IsGroupHom.presinv (snd h) (correction z))
      ∙ cong (λ a → fst h (fst z) HH.· HH.inv a) (correction-null z)
      ∙ cong (fst h (fst z) HH.·_) (GroupTheory.inv1g H) ∙ HH.·IdR (fst h (fst z))

    quotient-bound : ImageBound (suc n) (fst q)
    quotient-bound l f = PT.∣ (fst q ∘ f) , (λ i j p → p) ∣₁

  coordinate-bound : {m : ℕ} → ImageBound m (kernel-read h c) →
    ImageBound ((suc n) N.· m) (fst h)
  coordinate-bound kernel = extension h q quotient-bound
    (image-via (kernel-read h q) (kernel-read h c)
      (λ z → PT.∣ normalized z , normalized-read z ∣₁) kernel)

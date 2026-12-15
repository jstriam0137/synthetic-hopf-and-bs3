{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetectDegree where

-- Precomposing a self-map of S⁸ with the selected order-eight
-- multiple of ν₈ detects its degree modulo eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_)
open import Cubical.Data.Int.Properties using (-DistR·; pos·pos)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-comm; ·-assoc)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; mod-rUnitMul; zero-charac-gen)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·; ℤ·-negsuc)
open import StemSeven.Cyclic120 using (module Chart)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.EtaPre as Pre

X = π'Gr 7 (S₊∙ 8)
Y = π'Gr 10 (S₊∙ 8)
unit : fst X
unit = ∣ idfun∙ (S₊∙ 8) ∣₂
private module Generic (P Q : Group₀) (ι : fst P) (e : GroupEquiv (ℤGroup/ 24) Q) where
  module C = Chart 23 Q e
  mark : fst Q
  mark = pos 9 ℤ[ Q ]· C.generator

  private
    module Q = GroupStr (snd Q)
    power : GroupHom ℤGroup P
    power = _ℤ[ P ]· ι , makeIsGroupHom (distrℤ· P ι)

    abstract
      residue : (n : ℕ) → pos n ℤ[ Q ]· mark ≡ Q.1g → n ≡ 8 · (quotient n / 8)
      residue n p = sym (≡remainder+quotient 8 n) ∙ cong (_+ 8 · (quotient n / 8)) residue-zero
        where
        m : ℕ
        m = 9 · n
        q : ℕ
        q = quotient m / 24
        vanish : m mod 24 ≡ 0
        vanish = C.detect m (cong (λ k → pos k ℤ[ Q ]· C.generator) (·-comm 9 n)
          ∙ multiply Q C.generator n 9 ∙ p)
        residue-zero : n mod 8 ≡ 0
        residue-zero = mod-rUnitMul 8 n n ∙ cong (_mod 8)
          (sym (≡remainder+quotient 24 m) ∙ cong (_+ 24 · q) vanish
            ∙ sym (·-assoc 8 3 q) ∙ ·-comm 8 (3 · q))
          ∙ zero-charac-gen 8 (3 · q)

    Roots : ℤ → Type₀
    Roots z = Σ[ t ∈ ℤ ] (pos 8 ℤ[ ℤGroup ]· t ≡ z)

    positive : (n : ℕ) → pos n ℤ[ Q ]· mark ≡ Q.1g → Roots (pos n)
    positive n p = pos q , sym (ℤ·≡· (pos 8) (pos q))
      ∙ sym (pos·pos 8 q) ∙ cong pos (sym (residue n p))
      where q = quotient n / 8

    roots : (z : ℤ) → z ℤ[ Q ]· mark ≡ Q.1g → Roots z
    roots (pos n) p = positive n p
    roots (negsuc n) p = - t , sym (ℤ·≡· (pos 8) (- t)) ∙ sym (-DistR· (pos 8) t)
      ∙ cong -_ (ℤ·≡· (pos 8) t ∙ r)
      where
      h = sym (GroupTheory.invInv Q (pos (suc n) ℤ[ Q ]· mark))
        ∙ cong Q.inv (sym (ℤ·-negsuc Q n mark) ∙ p) ∙ GroupTheory.inv1g Q
      t = fst (positive (suc n) h)
      r = snd (positive (suc n) h)

  abstract
    transfer : (x : fst P) (pre : GroupHom P Q) (z : ℤ)
      → x ≡ z ℤ[ P ]· ι → fst pre ι ≡ mark → fst pre x ≡ Q.1g
      → Σ[ y ∈ fst P ] (pos 8 ℤ[ P ]· y ≡ x)
    transfer x pre z label eq p = fst power t ,
      sym (homPresℤ· power t (pos 8)) ∙ cong (fst power) r ∙ sym label
      where
      h : z ℤ[ Q ]· mark ≡ Q.1g
      h = cong (z ℤ[ Q ]·_) (sym eq)
        ∙ sym (homPresℤ· pre ι z) ∙ cong (fst pre) (sym label) ∙ p
      t : ℤ
      t = fst (roots z h)
      r : pos 8 ℤ[ ℤGroup ]· t ≡ z
      r = snd (roots z h)

module With (e : GroupEquiv (ℤGroup/ 24) Y) where
  module G = Generic X Y unit e
  open G public using (mark)

  abstract
    divide : (g : S₊∙ 8 →∙ S₊∙ 8) (v : S₊∙ 10 →∙ S₊∙ 7)
      → ∣ suspMap 9 v ∣₂ ≡ mark → ∣ g ∘∙ suspMap 9 v ∣₂ ≡ 1π' 11
      → Σ[ y ∈ fst X ] (pos 8 ℤ[ X ]· y ≡ ∣ g ∣₂)
    divide g v eq p = let k , r = πₙ'Sⁿ-gen-by-idfun 7 ∣ g ∣₂ in
      G.transfer ∣ g ∣₂ (Pre.With.At.by v (S₊∙ 8)) k r
        (cong ∣_∣₂ (∘∙-idʳ (suspMap 9 v)) ∙ eq) p

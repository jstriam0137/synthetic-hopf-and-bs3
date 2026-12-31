{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InvolutionRoots where

-- Every involution in a cyclic group of order divisible by four
-- admits a specified half. This property passes to products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-assoc; inj-sm·)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)

Halves : Group₀ → Type₀
Halves G = (x : fst G) → Period 2 G x → Σ[ y ∈ fst G ] pos 2 ℤ[ G ]· y ≡ x

abstract
  cyclic : (m k : ℕ) → 2 · (2 · m) ≡ suc k → Halves (ℤGroup/ suc k)
  cyclic m k t x p = pos l ℤ[ G ]· g , sym (multiply G g 2 l)
    ∙ cong (λ j → pos j ℤ[ G ]· g) (sym even) ∙ C.generates x
    where
    G : Group₀
    G = ℤGroup/ suc k
    module C = Chart k G idGroupEquiv
    g : fst G
    g = C.generator
    i : ℕ
    i = fst x
    q : ℕ
    q = quotient (2 · i) / suc k
    l : ℕ
    l = m · q
    v : (2 · i) mod suc k ≡ 0
    v = C.detect (2 · i) (multiply G g 2 i ∙ cong (pos 2 ℤ[ G ]·_) (C.generates x) ∙ p)
    even : i ≡ 2 · l
    even = inj-sm· {m = 1} {l = i} {n = 2 · l}
      (sym (≡remainder+quotient (suc k) (2 · i)) ∙ cong (_+ suc k · q) v
        ∙ cong (_· q) (sym t) ∙ sym (·-assoc 2 (2 · m) q) ∙ cong (2 ·_) (sym (·-assoc 2 m q)))

  pair : {G H : Group₀} → Halves G → Halves H → Halves (DirProd G H)
  pair h k (x , y) p = (fst (h x (cong fst p)) , fst (k y (cong snd p))) ,
    ≡-× (snd (h x (cong fst p))) (snd (k y (cong snd p)))

  transfer : {G H : Group₀} (e : GroupEquiv G H) → Halves G → Halves H
  transfer {G} {H} e h x p = fst (fst e) (fst r) , sym (homPresℤ· (GroupEquiv→GroupHom e) (fst r) (pos 2))
    ∙ cong (fst (fst e)) (snd r) ∙ secEq (fst e) x
    where
    r : Σ[ y ∈ fst G ] pos 2 ℤ[ G ]· y ≡ invEq (fst e) x
    r = h (invEq (fst e) x) (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) x p)

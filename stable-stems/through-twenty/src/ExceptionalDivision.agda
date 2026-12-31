{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ExceptionalDivision where

-- An exceptional cyclic column can be used without choosing a
-- compatible lift of a generator. A character on the preceding
-- group suffices if its generator comes from the fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)

private module CyclicComparison where
  -- If one map to a cyclic group hits a generator and factors
  -- through another map to the same group, their kernels coincide.
  -- Factoring on fibres suffices. No finiteness hypothesis is used.
  open import Cubical.Data.Nat using (ℕ; ·-comm)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open IsGroupHom

  module _ {B C : Group₀} (q r : GroupHom B C)
    (factors : (x : fst B) → isInKer q x → isInKer r x) where
    private
      module B = GroupStr (snd B)
      module C = GroupStr (snd C)

      same : (x y : fst B) → fst q x ≡ fst q y → fst r x ≡ fst r y
      same x y p = GroupTheory.·CancelR C (C.inv (fst r y))
        (sym (pres· (snd r) x (B.inv y) ∙ cong (fst r x C.·_) (presinv (snd r) y))
          ∙ factors (x B.· B.inv y) (pres· (snd q) _ _ ∙ cong₂ C._·_ p (presinv (snd q) y)
            ∙ C.·InvR _) ∙ sym (C.·InvR _))

    abstract
      reverse : (g : fst C) (span : (x : fst C) → Σ[ n ∈ ℕ ] pos n ℤ[ C ]· g ≡ x)
        (a : fst B) → fst r a ≡ g → (z : fst B) → isInKer r z → isInKer q z
      reverse g span a p z h =
        sym v ∙ cong (pos k ℤ[ C ]·_) (sym p) ∙ sym (homPresℤ· r a (pos k))
        ∙ same (pos k ℤ[ B ]· a) (pos l ℤ[ B ]· z) relation ∙ homPresℤ· r z (pos l)
        ∙ cong (pos l ℤ[ C ]·_) h ∙ rUnitℤ· C (pos l)
        where
        k l : ℕ
        k = fst (span (fst q z))
        l = fst (span (fst q a))
        v : pos k ℤ[ C ]· g ≡ fst q z
        v = snd (span (fst q z))
        relation : fst q (pos k ℤ[ B ]· a) ≡ fst q (pos l ℤ[ B ]· z)
        relation = homPresℤ· q a (pos k) ∙ cong (pos k ℤ[ C ]·_) (sym (snd (span (fst q a))))
          ∙ sym (multiply C g k l) ∙ cong (λ n → pos n ℤ[ C ]· g) (·-comm k l)
          ∙ multiply C g l k ∙ cong (pos l ℤ[ C ]·_) v ∙ sym (homPresℤ· q z (pos l))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFunCancel'; isConnected→isConnectedFun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod)
open import BoundaryDivision using (Period; Divisible)
open import MultipleLift using (Divides)
import FibreCohomology
import MultipleDetection
import BoundaryDivision

open IsGroupHom

module At {X B : Pointed₀} (f : X →∙ B) (m n : ℕ) (Y : Pointed₀) where
  module M = BoundaryDivision.At f m n

  open M using (D; E; i)
  A = π'Gr (2 + n) X
  C = π'Gr (2 + n) Y

  module Detect (cf : isConnected 4 (typ M.Q.fib)) (cy : isConnected 5 (typ Y))
    (top : isContr (fst (π'Gr (3 + n) Y)))
    (period : (v : fst C) → Period m C v)
    (τ : M.Q.fib →∙ Y) (test : Mod m (π'LES.fib τ) (4 + n)) where
    private module P = π'LES τ
    V = P.fib
    conn : isConnected 4 (typ V)
    conn = isConnectedFunCancel' (fst τ) (λ _ → tt) 4
      (isConnected→isConnectedFun 5 cy) (isConnected→isConnectedFun 4 cf) (pt Y)
    module L = MultipleDetection.By.On m V conn
    private
      m₁ = L.vanishing (suc n) test
      m₀ = L.vanishing n (λ G h → FibreCohomology.down G (3 + n) (test G h))
      ι = P.fib→A (2 + n)
      q = P.A→B (2 + n)
      δ = P.B→fib (2 + n)
      π = P.fib→A (3 + n)
      module D = GroupStr (snd D)
      module E = GroupStr (snd E)
      module C = GroupStr (snd C)

      abstract
        mono : isInjective ι
        mono x p = T.rec (GroupStr.is-set (snd (π'Gr (2 + n) V)) _ _)
          (λ { (y , e) → sym e ∙ cong (fst δ) (isContr→isProp top _ _) ∙ pres1 (snd δ) })
          (P.Ker-fib→A⊂Im-B→fib (2 + n) x p)

        detects : (x : fst E) → isInKer q x → Period m E x → x ≡ E.1g
        detects x p t = T.rec (E.is-set _ _)
          (λ { (y , h) → sym h ∙ cong (fst ι) (L.L.At.cancel n m₁ y
            (mono _ (homPresℤ· ι y (pos m) ∙ cong (pos m ℤ[ E ]·_) h ∙ t))) ∙ pres1 (snd ι) })
          (P.Ker-A→B⊂Im-fib→A (2 + n) x p)

        factor : (r : GroupHom E C) (x : fst E) → isInKer q x → isInKer r x
        factor r x h = T.rec (C.is-set _ _) (λ { (y , t) →
          T.rec (C.is-set _ _) (λ { (v , p) →
            sym (cong (fst r) t) ∙ sym (cong (fst (compGroupHom ι r)) p)
              ∙ homPresℤ· (compGroupHom ι r) v (pos m) ∙ period _ })
            (L.L.At.divide n m₀ y) }) (P.Ker-A→B⊂Im-fib→A (2 + n) x h)

    abstract
      divide : Divisible m D
      divide x = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (w , p) → fst π w , sym (homPresℤ· π w (pos m)) ∙ cong (fst π) p ∙ t })
        (L.L.At.divide (suc n) m₁ v) })
        (P.Ker-A→B⊂Im-fib→A (3 + n) x (isContr→isProp top _ _))

      gap : isContr (fst C) → Divides m M.π
      gap h = M.lift-boundary divide (λ v _ → detects v (isContr→isProp h _ _))

      transfer : (g : fst C) → ((x : fst C) → Σ[ k ∈ ℕ ] pos k ℤ[ C ]· g ≡ x)
        → (χ : GroupHom A C) → (a : fst A) → fst χ a ≡ g → isInKer (M.Q.A→B (2 + n)) a →
        Divides m M.π
      transfer g span χ a p death x y h = T.rec T.squash₁ (λ { (u , e) →
        M.lift-boundary divide (λ v t → detects v (CyclicComparison.reverse q r (factor r) g span u
          (cong (fst χ) e ∙ p) v (cong (fst χ) t ∙ pres1 (snd χ)))) x y h })
        (M.Q.Ker-A→B⊂Im-fib→A (2 + n) a death)
        where
        r : GroupHom E C
        r = compGroupHom i χ

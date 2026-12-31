{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IntegralQuotient where

-- A quotient of an infinite cyclic group with a prescribed kernel.
-- Keep the image of its chosen positive generator.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (toℕ-injective; fone)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; gen₁-by)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)

module At {G H : Group₀} (k : ℕ) (u : fst G) (s : gen₁-by G u)
    (degree : GroupHom G ℤGroup) (one : fst degree u ≡ pos 1)
    (f : GroupHom G H) (onto : isSurjective f) (kill : isInKer f (pos (2 + k) ℤ[ G ]· u))
    (ker : (x : fst G) → isInKer f x → T.∥ Σ[ v ∈ fst G ] pos (2 + k) ℤ[ G ]· v ≡ x ∥₁) where
  d = 2 + k
  C = ℤGroup/ d
  v = fst f u
  private
    module A = GroupStr (snd C)
    module B = GroupStr (snd H)
    module D = Generated H v (suc k) (sym (homPresℤ· f u (pos d)) ∙ kill)
    reduce : GroupHom G C
    reduce = compGroupHom degree (ℤ→Fin (suc k) , isHomℤ→Fin (suc k))

    abstract
      value : (j : ℕ) → fst reduce (pos j ℤ[ G ]· u) ≡ ℤ→Fin (suc k) (pos j)
      value j = cong (ℤ→Fin (suc k)) (homPresℤ· degree u (pos j)
        ∙ cong (pos j ℤ[ ℤGroup ]·_) one ∙ rUnitℤ·ℤ (pos j))

      detect : (x : fst G) → isInKer f x → isInKer reduce x
      detect x e = T.rec (A.is-set _ _) (λ { (w , t) → cong (fst reduce) (sym t)
        ∙ homPresℤ· reduce w (pos d) ∙ Chart.period (suc k) C idGroupEquiv _ }) (ker x e)

      inject : isInjective D.hom
      inject i p = sym (toℕ-injective {k = d} {fj = ℤ→Fin (suc k) (pos (fst i))} {fk = i}
        (<→mod≡id (fst i) d (<ᵗ→< {n = fst i} {m = d} (snd i)))) ∙ sym (value (fst i))
        ∙ detect (pos (fst i) ℤ[ G ]· u) (homPresℤ· f u (pos (fst i)) ∙ p)

      surject : isSurjective D.hom
      surject x = T.map (λ { (y , p) → let j , e = s y in (j ℤ[ C ]· fone) ,
        homPresℤ· D.hom fone j ∙ cong (j ℤ[ H ]·_) (B.·IdR v)
        ∙ sym (homPresℤ· f u j) ∙ cong (fst f) (sym e) ∙ p }) (onto x)

  chart : GroupEquiv C H
  chart = BijectionIsoToGroupEquiv (bijIso D.hom inject surject)

  marked : fst (fst chart) fone ≡ v
  marked = B.·IdR v

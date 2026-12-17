{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaSigmaLift where
open import Cubical.Foundations.Prelude hiding (lift; lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.Data.Empty
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import SuspensionComposition using (iterate)
open import SixDescent using (A₆; E₆)
open import SevenDescent using (lower; descent)
open import NineWhitehead using (ησ; agree; bottom; desuspend)
import CriticalSuspension
open CriticalSuspension.Square using (E)
open CriticalSuspension.Lifts using (E-ση)
open import LowClassification using (thirteen-five)
open import MarkedProducts using (ση; ση-nonzero)
open import Cubical.Data.Fin.Base using (Fin)
import Epsilon
open IsGroupHom

-- Of the two lifts of ση on S⁹, ησ descends to S⁶. Neither
-- can descend to S⁵, where the only possible nonzero image is ε.
abstract
  lift : isInIm lower ησ
  lift = T.map (λ { (v , t) → v , t ∙ desuspend }) (descent bottom)

  missed : ¬ isInIm (iterate 12 4 5) ση
  missed = T.rec Cubical.Data.Empty.isProp⊥ λ { (x , q) →
    absent (invEq e x) (cong (fst (iterate 12 4 5)) (secEq e x) ∙ q) }
    where
    e : Fin 2 ≃ π' 13 (S₊∙ 5)
    e = fst thirteen-five
    absent : (a : Fin 2) → ¬ (fst (iterate 12 4 5) (fst e a) ≡ ση)
    absent (0 , _) p = ση-nonzero (sym p ∙ cong (fst (iterate 12 4 5)) (pres1 (snd thirteen-five)) ∙ pres1 (snd (iterate 12 4 5)))
    absent (1 , _) p = Epsilon.distinct p
    absent (2 , ())

  obstruction : (v : fst A₆) → fst lower v ≡ ησ → ¬ isInIm (iterate 12 4 2) (fst E₆ v)
  obstruction v p q = missed (T.map (λ { (x , t) → x , cong (fst (iterate 14 6 3)) t
    ∙ cong (fst E) p ∙ agree ∙ E-ση }) q)
